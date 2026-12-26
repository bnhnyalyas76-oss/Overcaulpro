import ast, json, operator, os, random, re, shutil, subprocess
import sys, tempfile, textwrap, threading, time
from concurrent.futures import ThreadPoolExecutor


class _ReturnSignal(Exception):
    def __init__(self, value=None):
        self.value = value
        super().__init__()


class _BreakSignal(Exception): pass
class _ContinueSignal(Exception): pass


class Env(dict):
    def __init__(self, parent=None, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.parent = parent

    def lookup(self, name):
        if name in self:
            return self[name]
        if self.parent is not None:
            return self.parent.lookup(name)
        raise NameError(f"'{name}' غير معرّف")

    def get(self, name, default=None):
        try: return self.lookup(name)
        except NameError: return default

    def __contains__(self, name):
        if super().__contains__(name): return True
        if self.parent is not None: return name in self.parent
        return False


class ClassObj:
    def __init__(self, name, parents, methods, attrs):
        self.name, self.parents, self.methods, self.attrs = name, parents, methods, attrs

    def find_method(self, name):
        if name in self.methods: return self.methods[name]
        for p in self.parents:
            m = p.find_method(name)
            if m: return m
        return None

    def find_attr(self, name):
        if name in self.attrs: return self.attrs[name]
        for p in self.parents:
            a = p.find_attr(name)
            if a is not None: return a
        return None

    def __repr__(self): return f"<class {self.name}>"


class Instance:
    def __init__(self, cls):
        self.cls, self.attrs = cls, {}

    def get_attr(self, name):
        if name in self.attrs: return self.attrs[name]
        m = self.cls.find_method(name)
        if m: return ("__bound__", self, name)
        a = self.cls.find_attr(name)
        if a is not None: return a
        raise AttributeError(f"'{self.cls.name}' لا يملك '{name}'")

    def set_attr(self, name, value): self.attrs[name] = value
    def __repr__(self): return f"<{self.cls.name} instance>"


class OverCaulShield:
    MAX_VARS = 10000
    MAX_LOOP = 1000
    MAX_RECURSION = 50
    MAX_EXPR_LEN = 500
    MAX_VALUE_SIZE = 100_000
    EXEC_TIMEOUT = 15

    SAFE_OPS = {
        ast.Add: operator.add, ast.Sub: operator.sub,
        ast.Mult: operator.mul, ast.Div: operator.truediv,
        ast.FloorDiv: operator.floordiv, ast.Mod: operator.mod,
        ast.Pow: operator.pow,
        ast.USub: operator.neg, ast.UAdd: operator.pos,
    }

    @staticmethod
    def validate_text(expr):
        if len(str(expr)) > OverCaulShield.MAX_EXPR_LEN:
            raise MemoryError("درع: تجاوز طول التعبير.")

    @staticmethod
    def validate_value_size(val):
        if len(str(val)) > OverCaulShield.MAX_VALUE_SIZE:
            raise MemoryError("درع: تجاوز حجم القيمة.")

    @classmethod
    def safe_arithmetic(cls, expr_str):
        def _eval(node):
            if isinstance(node, ast.Constant) and not isinstance(node.value, bool):
                if isinstance(node.value, (int, float, str)): return node.value
            elif isinstance(node, ast.BinOp) and type(node.op) in cls.SAFE_OPS:
                l, r = _eval(node.left), _eval(node.right)
                if isinstance(node.op, ast.Div) and r == 0:
                    raise ZeroDivisionError("Division by zero")
                return cls.SAFE_OPS[type(node.op)](l, r)
            elif isinstance(node, ast.UnaryOp) and type(node.op) in cls.SAFE_OPS:
                return cls.SAFE_OPS[type(node.op)](_eval(node.operand))
            raise ValueError("عملية غير مسموحة")
        return _eval(ast.parse(expr_str, mode='eval').body)


class LanguageDetector:
    PATTERNS = [
        (r'\bconsole\.(log|error|warn|info)\s*\(', 'js'),
        (r'\b(const|let)\s+\w+\s*=', 'js'),
        (r'=>\s*[\{\(]', 'js'),
        (r'\brequire\s*\(\s*[\'"]', 'js'),
        (r'^\s*#include\s*<(iostream|string|vector|map)>', 'cpp'),
        (r'\bstd::', 'cpp'),
        (r'\b(cout|cin|endl)\b', 'cpp'),
        (r'\btemplate\s*<', 'cpp'),
        (r'^\s*#include\s*<stdio\.h>', 'c'),
        (r'\b(printf|scanf|sprintf)\s*\(', 'c'),
        (r'^\s*fn\s+\w+\s*\(', 'rust'),
        (r'\blet\s+mut\b', 'rust'),
        (r'\b(println|format|vec)!\s*\(', 'rust'),
        (r'^\s*use\s+std::', 'rust'),
        (r'^\s*package\s+main\b', 'go'),
        (r'^\s*func\s+\w+\s*\(', 'go'),
        (r'\bfmt\.Print', 'go'),
        (r'^\s*def\s+\w+\s*\(', 'python'),
        (r'^\s*import\s+\w+', 'python'),
        (r'^\s*from\s+\w+\s+import\b', 'python'),
        (r'^\s*class\s+\w+\s*[\(:]', 'python'),
        (r'<\?php', 'php'),
        (r'^\s*puts\s+', 'ruby'),
        (r'^\s*require\s+[\'"]', 'ruby'),
        (r'\bpublic\s+static\s+void\s+main\b', 'java'),
        (r'\bSystem\.out\.println\b', 'java'),
        (r'^\s*fun\s+\w+\s*\(', 'kotlin'),
        (r'^\s*import\s+(Foundation|Swift)\b', 'swift'),
        (r'\bconst\s+\w+\s*=\s*@import\b', 'zig'),
        (r'^\s*main\s*=\s*do\b', 'haskell'),
        (r'\bputStrLn\b', 'haskell'),
        (r'^\s*defmodule\s+', 'elixir'),
        (r'^#!/bin/(ba)?sh', 'bash'),
        (r'^\s*local\s+\w+\s*=', 'lua'),
        (r'^\s*library\s*\(', 'r'),
        (r'^\s*use\s+strict\b', 'perl'),
    ]

    @classmethod
    def detect(cls, code):
        for pattern, lang in cls.PATTERNS:
            if re.search(pattern, code, re.MULTILINE): return lang
        return None


class OverCaulUnifiedBridge:
    def __init__(self):
        self.lang_aliases = {
            "بايثون": "python", "python": "python", "py": "python",
            "بايثون3": "python3", "python3": "python3", "py3": "python3",
            "جافاسكريبت": "js", "javascript": "js", "js": "js", "node": "js", "nodejs": "js",
            "سي_بلس_بلس": "cpp", "cpp": "cpp", "c++": "cpp", "سي++": "cpp",
            "سي": "c", "c": "c",
            "رست": "rust", "rust": "rust", "rs": "rust",
            "جو": "go", "go": "go", "golang": "go",
            "بي_اتش_بي": "php", "php": "php",
            "روبي": "ruby", "ruby": "ruby", "rb": "ruby",
            "لوا": "lua", "lua": "lua",
            "باش": "bash", "bash": "bash", "sh": "bash", "shell": "bash",
            "كوتلن": "kotlin", "kotlin": "kotlin", "kt": "kotlin",
            "سويفت": "swift", "swift": "swift",
            "هاسكل": "haskell", "haskell": "haskell", "hs": "haskell",
            "اليكسير": "elixir", "elixir": "elixir", "ex": "elixir",
            "ايرلانغ": "erlang", "erlang": "erlang", "erl": "erlang",
            "جوليا": "julia", "julia": "julia", "jl": "julia",
            "زيغ": "zig", "zig": "zig",
            "جافا": "java", "java": "java",
            "سكالا": "scala", "scala": "scala",
            "دارت": "dart", "dart": "dart",
            "كلوژر": "clojure", "clojure": "clojure", "clj": "clojure",
            "ار": "r", "r": "r",
            "بيرل": "perl", "perl": "perl", "pl": "perl",
            "فورتران": "fortran", "fortran": "fortran",
            "نيم": "nim", "nim": "nim",
            "كرستال": "crystal", "crystal": "crystal",
            "اودين": "odin", "odin": "odin",
            "في": "v", "vlang": "v",
            "بيانات": "python", "data": "python", "ذكاء": "python", "ai": "python",
            "سرعة": "cpp", "speed": "cpp", "استجابة": "cpp", "performance": "cpp",
            "واجهة": "js", "ui": "js", "تفاعل": "js", "frontend": "js",
            "خادم": "go", "server": "go", "backend": "go",
            "علمي": "julia", "scientific": "julia",
        }
        self.runners = {
            "python": {"ext": ".py", "cmd": [sys.executable, "{file}"]},
            "python3": {"ext": ".py", "cmd": [sys.executable, "{file}"]},
            "js": {"ext": ".js", "cmd": ["node", "{file}"]},
            "cpp": {"ext": ".cpp", "compile": ["g++", "-O3", "-std=c++17", "{file}", "-o", "{exe}"], "cmd": ["{exe}"]},
            "c": {"ext": ".c", "compile": ["gcc", "-O3", "-std=c11", "{file}", "-o", "{exe}"], "cmd": ["{exe}"]},
            "rust": {"ext": ".rs", "compile": ["rustc", "-O", "{file}", "-o", "{exe}"], "cmd": ["{exe}"]},
            "go": {"ext": ".go", "cmd": ["go", "run", "{file}"]},
            "php": {"ext": ".php", "cmd": ["php", "{file}"]},
            "ruby": {"ext": ".rb", "cmd": ["ruby", "{file}"]},
            "lua": {"ext": ".lua", "cmd": ["lua", "{file}"]},
            "bash": {"ext": ".sh", "cmd": ["bash", "{file}"]},
            "kotlin": {"ext": ".kts", "cmd": ["kotlinc", "-script", "{file}"]},
            "swift": {"ext": ".swift", "cmd": ["swift", "{file}"]},
            "haskell": {"ext": ".hs", "cmd": ["runghc", "{file}"]},
            "elixir": {"ext": ".exs", "cmd": ["elixir", "{file}"]},
            "erlang": {"ext": ".escript", "cmd": ["escript", "{file}"]},
            "julia": {"ext": ".jl", "cmd": ["julia", "{file}"]},
            "zig": {"ext": ".zig", "compile": ["zig", "build-exe", "{file}", "-femit-bin={exe}"], "cmd": ["{exe}"]},
            "java": {"ext": ".java", "compile": ["javac", "{file}"], "cmd": ["java", "-cp", "{dir}", "unit"]},
            "scala": {"ext": ".scala", "cmd": ["scala", "{file}"]},
            "dart": {"ext": ".dart", "cmd": ["dart", "{file}"]},
            "clojure": {"ext": ".clj", "cmd": ["clojure", "{file}"]},
            "r": {"ext": ".r", "cmd": ["Rscript", "{file}"]},
            "perl": {"ext": ".pl", "cmd": ["perl", "{file}"]},
            "fortran": {"ext": ".f90", "compile": ["gfortran", "-O2", "{file}", "-o", "{exe}"], "cmd": ["{exe}"]},
            "nim": {"ext": ".nim", "cmd": ["nim", "c", "-r", "{file}"]},
            "crystal": {"ext": ".cr", "cmd": ["crystal", "run", "{file}"]},
            "odin": {"ext": ".odin", "cmd": ["odin", "run", "{file}"]},
            "v": {"ext": ".v", "cmd": ["v", "run", "{file}"]},
        }
        self._compile_cache = {}
        self._cache_lock = threading.Lock()

    def register_language(self, aliases_list, ext, run_cmd, compile_cmd=None):
        if not aliases_list: raise ValueError("aliases_list must not be empty")
        canonical = aliases_list[0].lower()
        self.runners[canonical] = {"ext": ext, "cmd": run_cmd, "compile": compile_cmd}
        for a in aliases_list: self.lang_aliases[a.lower()] = canonical

    def _code_hash(self, lang, code):
        import hashlib
        h = hashlib.sha256()
        h.update(lang.encode('utf-8')); h.update(b"\x00"); h.update(code.encode('utf-8'))
        return h.hexdigest()[:16]

    def _get_cached_exe(self, key):
        with self._cache_lock: return self._compile_cache.get(key)

    def _set_cached_exe(self, key, path):
        with self._cache_lock: self._compile_cache[key] = path

    def _prepare_unified_code(self, lang, code, state_file_path):
        safe_path = json.dumps(state_file_path)
        if lang in ("python", "python3"):
            return (
                f"import json\n"
                f"with open({safe_path}, 'r', encoding='utf-8') as _f: mem = json.load(_f)\n"
                f"def get(k, d=None): return mem.get(k, d)\n"
                f"def set(k, v):\n"
                f"    mem[k] = v\n"
                f"    with open({safe_path}, 'w', encoding='utf-8') as _f: json.dump(mem, _f, default=str)\n"
            ) + code
        elif lang == "js":
            return (
                f"const _fs = require('fs');\n"
                f"let mem = JSON.parse(_fs.readFileSync({safe_path}, 'utf8'));\n"
                f"const get = (k, d=null) => (k in mem ? mem[k] : d);\n"
                f"const set = (k, v) => {{ mem[k] = v; _fs.writeFileSync({safe_path}, JSON.stringify(mem)); }};\n"
            ) + code
        elif lang == "php":
            return (
                f"<?php\n$mem = json_decode(file_get_contents({safe_path}), true);\n"
                f"function get($k, $d=null) {{ global $mem; return $mem[$k] ?? $d; }}\n"
                f"function set($k, $v) {{ global $mem; $mem[$k] = $v; file_put_contents({safe_path}, json_encode($mem)); }}\n?>\n"
            ) + code
        elif lang == "ruby":
            return (
                f"require 'json'\n"
                f"MEM = JSON.parse(File.read({safe_path}))\n"
                f"def get(k, d=nil); MEM[k] || d; end\n"
                f"def set(k, v); MEM[k] = v; File.write({safe_path}, JSON.dump(MEM)); end\n"
            ) + code
        elif lang == "cpp":
            return (
                '#include <iostream>\n#include <string>\n#include <cstdlib>\n'
                'namespace _OC {\n'
                '    inline std::string get(const std::string& k) {\n'
                '        std::string full = "_OC_" + k;\n'
                '        const char* v = std::getenv(full.c_str());\n'
                '        return v ? std::string(v) : "";\n'
                '    }\n'
                '    template<typename T> void set(const std::string& k, T v) {\n'
                '        std::cout << "__OC_SYNC__:" << k << "=" << v << std::endl;\n'
                '    }\n'
                '}\nusing _OC::get;\nusing _OC::set;\n'
            ) + code
        elif lang == "c":
            return (
                '#include <stdio.h>\n#include <stdlib.h>\n'
                'static inline const char* get(const char* k) {\n'
                '    static char buf[1024];\n'
                '    snprintf(buf, sizeof(buf), "_OC_%s", k);\n'
                '    const char* v = getenv(buf);\n'
                '    return v ? v : "";\n'
                '}\n'
                'static inline void _set_int(const char* k, int v) { printf("__OC_SYNC__:%s=%d\\n", k, v); }\n'
                'static inline void _set_double(const char* k, double v) { printf("__OC_SYNC__:%s=%g\\n", k, v); }\n'
                'static inline void _set_str(const char* k, const char* v) { printf("__OC_SYNC__:%s=%s\\n", k, v); }\n'
                '#define set(k, v) _Generic((v), int: _set_int, long: _set_int, double: _set_double, float: _set_double, char*: _set_str, const char*: _set_str)(k, v)\n'
            ) + code
        elif lang == "rust":
            return (
                'fn get(k: &str) -> String {\n'
                '    let full = format!("_OC_{}", k);\n'
                '    std::env::var(&full).unwrap_or_default()\n'
                '}\n'
                'fn set<T: std::fmt::Display>(k: &str, v: T) {\n'
                '    println!("__OC_SYNC__:{}={}", k, v);\n'
                '}\n'
            ) + code
        elif lang == "go":
            if "package main" not in code:
                return (
                    'package main\nimport (\n    "fmt"\n    "os"\n)\n'
                    'func get(k string) string { return os.Getenv("_OC_" + k) }\n'
                    'func set(k string, v interface{}) { fmt.Printf("__OC_SYNC__:%s=%v\\n", k, v) }\n'
                ) + code
            return code
        elif lang == "bash":
            return (
                'oc_get() { local v="_OC_$1"; echo "${!v}"; }\n'
                'oc_set() { echo "__OC_SYNC__:$1=$2"; }\n'
            ) + code
        return code

    def run_embedded(self, raw_lang, code, memory_snapshot, stream_id):
        clean_lang = re.sub(r'[^a-zA-Z0-9_\+\u0600-\u06FF]', '', raw_lang.lower().strip())
        lang = self.lang_aliases.get(clean_lang, clean_lang)
        if not lang or lang not in self.runners:
            detected = LanguageDetector.detect(code)
            if detected: lang = detected
        spec = self.runners.get(lang) or {"ext": f".{lang or 'txt'}", "cmd": [lang or "python", "{file}"]}
        synced_vars = {}
        tag = f"[OverCaul::{lang}]"

        with tempfile.TemporaryDirectory() as tmpdir:
            src_file = os.path.join(tmpdir, f"unit{spec['ext']}")
            bin_file = os.path.join(tmpdir, "unit.exe" if os.name == "nt" else "unit")
            state_file = os.path.join(tmpdir, "oc_state.json")

            with open(state_file, "w", encoding="utf-8") as sf:
                json.dump(memory_snapshot, sf, ensure_ascii=False, default=str)

            full_code = self._prepare_unified_code(lang, code, state_file)
            with open(src_file, "w", encoding="utf-8") as f: f.write(full_code)

            env = os.environ.copy()
            if lang in ("cpp", "c", "rust", "go", "bash", "zig", "fortran"):
                for k, v in memory_snapshot.items(): env[f"_OC_{k}"] = str(v)

            try:
                if spec.get("compile"):
                    compiler = spec["compile"][0]
                    if not shutil.which(compiler):
                        return f"{tag}: المترجم '{compiler}' غير مثبت.", {}
                    c_cmd = [c.format(file=src_file, exe=bin_file, dir=tmpdir) for c in spec["compile"]]
                    c_res = subprocess.run(c_cmd, capture_output=True, text=True,
                                           encoding='utf-8', errors='replace', env=env,
                                           timeout=OverCaulShield.EXEC_TIMEOUT)
                    if c_res.returncode != 0:
                        return f"{tag} خطأ ترجمة:\n{c_res.stderr.strip()}", {}

                runner_cmd = spec["cmd"][0]
                if "{" not in runner_cmd and not shutil.which(runner_cmd):
                    return f"{tag}: مشغل '{runner_cmd}' غير متوفر.", {}

                r_cmd = [c.format(file=src_file, exe=bin_file, dir=tmpdir) for c in spec["cmd"]]
                res = subprocess.run(r_cmd, capture_output=True, text=True,
                                     encoding='utf-8', errors='replace', env=env,
                                     timeout=OverCaulShield.EXEC_TIMEOUT)

                if os.path.exists(state_file):
                    try:
                        with open(state_file, "r", encoding="utf-8") as sf:
                            updated = json.load(sf)
                            if isinstance(updated, dict): synced_vars.update(updated)
                    except json.JSONDecodeError: pass

                out_lines = []
                for line in res.stdout.splitlines():
                    if line.startswith("__OC_SYNC__:") and "=" in line:
                        k, v_str = line[len("__OC_SYNC__:"):].split("=", 1)
                        try: synced_vars[k.strip()] = json.loads(v_str.strip())
                        except Exception: synced_vars[k.strip()] = v_str.strip()
                    else: out_lines.append(f"{tag}: {line}")

                if res.returncode != 0:
                    if res.stderr.strip(): out_lines.append(f"{tag} خطأ: {res.stderr.strip()}")
                elif res.stderr.strip():
                    out_lines.append(f"{tag} تحذير: {res.stderr.strip()}")

                return "\n".join(out_lines), synced_vars
            except subprocess.TimeoutExpired:
                return f"{tag}: تجاوز الوقت ({OverCaulShield.EXEC_TIMEOUT}s).", {}
            except Exception as e:
                return f"{tag} خطأ: {e}", {}

    def run_parallel(self, tasks, memory_snapshot):
        results = {}
        def _run(task):
            lang, code, sid = task
            return sid, self.run_embedded(lang, code, memory_snapshot, sid)
        with ThreadPoolExecutor(max_workers=min(len(tasks), 8)) as ex:
            futures = [ex.submit(_run, t) for t in tasks]
            for f in futures:
                try:
                    sid, (out, synced) = f.result()
                    results[sid] = {"out": out, "synced": synced}
                except Exception as e:
                    results[str(f)] = {"out": f"خطأ: {e}", "synced": {}}
        return results


class WebRequest:
    def __init__(self, method, path, query, body, headers, params):
        self.method, self.path, self.query = method, path, query
        self.body, self.headers, self.params = body, headers, params
    def json(self):
        try: return json.loads(self.body) if self.body else None
        except Exception: return None


class WebResponse:
    def __init__(self, body="", status=200, content_type="text/html; charset=utf-8", headers=None):
        self.body, self.status = body, status
        self.content_type = content_type
        self.headers = headers or {}


class OverCaulExtensions:
    def __init__(self): self.registry = {}
    def register(self, name, fn, aliases=None):
        self.registry[name.lower()] = fn
        if aliases:
            for a in aliases: self.registry[a.lower()] = fn
    def get(self, name): return self.registry.get(name.lower())
    def has(self, name): return name.lower() in self.registry


class OverCaulWeb:
    def __init__(self):
        self.routes = {}
        self.method_routes = {}
        self._server = None
        self._thread = None
        self._running = False
        self._pattern_cache = {}

    def route(self, path, handler, method=None):
        if method: self.method_routes[(method.upper(), path)] = handler
        else: self.routes[path] = handler

    def _compile(self, pattern):
        if pattern in self._pattern_cache: return self._pattern_cache[pattern]
        regex_str = re.sub(r'<(\w+)>', r'(?P<\1>[^/]+)', pattern)
        compiled = re.compile("^" + regex_str + "$")
        self._pattern_cache[pattern] = compiled
        return compiled

    def match(self, method, path):
        key = (method, path)
        if key in self.method_routes: return self.method_routes[key], {}
        if path in self.routes: return self.routes[path], {}
        for (m, p), h in self.method_routes.items():
            if m != method: continue
            mt = self._compile(p).match(path)
            if mt: return h, mt.groupdict()
        for p, h in self.routes.items():
            mt = self._compile(p).match(path)
            if mt: return h, mt.groupdict()
        return None, {}


class OverCaulPro:
    VERSION = "10.0 Pro Complete"
    IDENT = r'[^\W\d_][\w]*'

    def __init__(self):
        self.memory = Env()
        self.functions = {}
        self.classes = {}
        self.extensions = OverCaulExtensions()
        self.web = OverCaulWeb()
        self.lock = threading.RLock()
        self.bridge = OverCaulUnifiedBridge()
        self._call_depth = 0

        self.core_cmds = {
            "print": self._cmd_print, "repeat": self._cmd_repeat, "call": self._cmd_call,
            "list": self._cmd_list, "find": self._cmd_find, "save": self._cmd_save,
            "load": self._cmd_load, "import": self._cmd_import, "parallel": self._cmd_parallel,
            "register": self._cmd_register, "route": self._cmd_route, "serve": self._cmd_serve,
            "stop_serve": self._cmd_stop_serve,
            "len": self._b_len, "type": self._b_type, "range": self._b_range,
            "abs": self._b_abs, "min": self._b_min, "max": self._b_max, "sum": self._b_sum,
            "str": self._b_str, "int": self._b_int, "float": self._b_float, "bool": self._b_bool,
            "input": self._b_input, "sorted": self._b_sorted, "reversed": self._b_reversed,
            "round": self._b_round, "any": self._b_any, "all": self._b_all,
            "dict": self._b_dict, "set": self._b_set, "tuple": self._b_tuple,
            "map": self._b_map, "filter": self._b_filter, "open": self._b_open,
            "isinstance": self._b_isinstance, "response": self._b_web_response,
            "json": self._b_web_json, "static": self._b_web_static, "wait": self._b_wait,
        }

        self.aliases = {
            "print": "print", "echo": "print", "اطبع": "print", "اظهر": "print",
            "if": "if", "when": "if", "اذا": "if", "إذا": "if",
            "elif": "elif", "والا_اذا": "elif",
            "else": "else", "والا": "else",
            "repeat": "repeat", "كرر": "repeat",
            "while": "while", "طالما": "while", "بينما": "while",
            "for": "for", "لكل": "for",
            "class": "class", "صنف": "class", "فئة": "class",
            "func": "func", "دالة": "func", "داله": "func", "def": "func",
            "lambda": "lambda", "لامدا": "lambda",
            "call": "call", "ناد": "call", "استدع": "call",
            "return": "return", "ارجع": "return", "أرجع": "return",
            "break": "break", "اوقف": "break", "اكسر": "break",
            "continue": "continue", "استمر": "continue", "تخطى": "continue",
            "try": "try", "حاول": "try",
            "except": "except", "التقط": "except", "امسك": "except",
            "finally": "finally", "اخيرا": "finally",
            "with": "with", "مع": "with",
            "match": "match", "طابق": "match",
            "case": "case", "حالة": "case",
            "import": "import", "استورد": "import",
            "list": "list", "قائمة": "list",
            "find": "find", "ابحث": "find",
            "save": "save", "احفظ": "save",
            "load": "load", "حمل": "load",
            "parallel": "parallel", "توازي": "parallel",
            "register": "register", "سجل": "register",
            "route": "route", "مسار": "route",
            "serve": "serve", "خدم": "serve",
            "stop_serve": "stop_serve", "ايقاف_الخدمة": "stop_serve",
            "len": "len", "طول": "len", "type": "type", "نوع": "type",
            "range": "range", "نطاق": "range", "abs": "abs", "مطلق": "abs",
            "min": "min", "ادنى": "min", "max": "max", "اقصى": "max",
            "sum": "sum", "مجموع": "sum", "str": "str", "نص": "str",
            "int": "int", "عدد_صحيح": "int", "float": "float", "عشري": "float",
            "bool": "bool", "منطقي": "bool", "input": "input", "ادخل": "input",
            "sorted": "sorted", "مرتب": "sorted", "reversed": "reversed", "معكوس": "reversed",
            "round": "round", "قرب": "round", "any": "any", "اي": "any",
            "all": "all", "كل": "all", "dict": "dict", "قاموس": "dict",
            "set": "set", "مجموعة": "set", "tuple": "tuple", "زوج": "tuple",
            "map": "map", "طبق": "map", "filter": "filter", "رشح": "filter",
            "open": "open", "افتح": "open", "isinstance": "isinstance",
            "response": "response", "استجابة": "response",
            "json": "json", "جسون": "json",
            "static": "static", "ثابت": "static",
            "wait": "wait", "انتظر": "wait",
        }

    def _is_empty(self, val):
        if val is None or val == "": return True
        if isinstance(val, str):
            if val in ("اسم_غير_معرف", "غير_معرف", "undefined", "null", "None") or val.startswith("اسم_غير"):
                return True
        return False

    def _split_null_coalesce(self, expr):
        in_quote, i = None, 0
        while i < len(expr):
            c = expr[i]
            if in_quote:
                if c == in_quote and (i == 0 or expr[i - 1] != '\\'): in_quote = None
            elif c in ('"', "'"): in_quote = c
            elif expr[i:i + 2] == "??": return expr[:i], expr[i + 2:]
            i += 1
        return expr, None

    def _split_smart(self, text, delimiter=","):
        parts, cur, depth, q = [], [], 0, None
        for i, ch in enumerate(text):
            if q:
                cur.append(ch)
                if ch == q and (i == 0 or text[i - 1] != '\\'): q = None
            elif ch in ('"', "'"): q = ch; cur.append(ch)
            elif ch in "([{": depth += 1; cur.append(ch)
            elif ch in ")]}": depth -= 1; cur.append(ch)
            elif ch == delimiter and depth == 0:
                parts.append("".join(cur).strip()); cur = []
            else: cur.append(ch)
        if cur: parts.append("".join(cur).strip())
        return parts

    def _split_args(self, text):
        tokens, cur, q, depth = [], [], None, 0
        for i, ch in enumerate(text):
            if q:
                cur.append(ch)
                if ch == q and (i == 0 or text[i - 1] != '\\'): q = None
            elif ch in ('"', "'"): q = ch; cur.append(ch)
            elif ch in "([{": depth += 1; cur.append(ch)
            elif ch in ")]}": depth -= 1; cur.append(ch)
            elif ch in " \t" and depth == 0:
                if cur: tokens.append("".join(cur)); cur = []
            else: cur.append(ch)
        if cur: tokens.append("".join(cur))
        return tokens

    def _expand_vars(self, text, ctx=None):
        if ctx is None: ctx = self.memory
        ph_open, ph_close = "\x00OPEN\x00", "\x00CLOSE\x00"
        text = text.replace("{{", ph_open).replace("}}", ph_close)
        def repl(m):
            try: return str(self._eval_expr(m.group(1).strip(), ctx))
            except Exception: return m.group(0)
        text = re.sub(r'\{([^{}]+)\}', repl, text)
        return text.replace(ph_open, "{").replace(ph_close, "}")

    def _strip_inline_comment(self, line):
        q = None
        for i, c in enumerate(line):
            if q:
                if c == q and (i == 0 or line[i - 1] != '\\'): q = None
            elif c in ('"', "'"): q = c
            elif c == "#" or line[i:i + 2] == "//": return line[:i].rstrip()
        return line

    def _preprocess_semicolons(self, code):
        result = []
        for line in code.splitlines():
            cleaned = self._strip_inline_comment(line)
            if ";" in cleaned: result.extend(self._split_smart(cleaned, ";"))
            else: result.append(cleaned)
        return "\n".join(result)

    def _find_op(self, expr, op):
        depth, q, i = 0, None, 0
        while i <= len(expr) - len(op):
            c = expr[i]
            if q:
                if c == q and (i == 0 or expr[i - 1] != '\\'): q = None
            elif c in ('"', "'"): q = c
            elif c in "([{": depth += 1
            elif c in ")]}": depth -= 1
            elif depth == 0 and expr[i:i + len(op)] == op: return i
            i += 1
        return -1

    def _is_simple_string(self, expr):
        if len(expr) < 2: return False
        q = expr[0]
        if q not in ('"', "'") or expr[-1] != q: return False
        inner = expr[1:-1]
        i = 0
        while i < len(inner):
            if inner[i] == '\\': i += 2; continue
            if inner[i] == q: return False
            i += 1
        return True

    def _to_str(self, val, ctx=None):
        if isinstance(val, Instance):
            for name in ("__str__", "نص"):
                m = val.cls.find_method(name)
                if m:
                    params, body, closure = m
                    local = Env(parent=closure)
                    local["self"] = val
                    self._call_depth += 1
                    try:
                        result = self._execute(body, local)
                        return str(result)
                    except _ReturnSignal as sig: return str(sig.value)
                    finally: self._call_depth -= 1
        return str(val)

    def _eval_expr(self, expr, ctx=None):
        if not isinstance(expr, str): return expr
        if ctx is None: ctx = self.memory
        expr = expr.strip()
        if not expr: return 0

        left_raw, right_raw = self._split_null_coalesce(expr)
        if right_raw is not None:
            lv = self._eval_expr(left_raw, ctx)
            return self._eval_expr(right_raw, ctx) if self._is_empty(lv) else lv

        m_tern = self._match_ternary(expr)
        if m_tern:
            tp, cp, fp = m_tern
            return self._eval_expr(tp, ctx) if self._eval_condition(cp, ctx) else self._eval_expr(fp, ctx)

        low = expr.lower()
        if low in ("true", "صحيح", "نعم"): return True
        if low in ("false", "خطأ", "لا"): return False
        if low in ("none", "null", "nil", "لا_شيء"): return None

        if self._is_simple_string(expr): return expr[1:-1]

        comp_val, is_comp = self._try_comprehension(expr, ctx)
        if is_comp: return comp_val

        if expr.startswith("{") and expr.endswith("}"):
            inner = expr[1:-1].strip()
            if not inner: return {}
            items = self._split_smart(inner)
            if any(":" in item for item in items):
                d = {}
                for item in items:
                    if ":" not in item: continue
                    k, v = item.split(":", 1)
                    d[self._eval_expr(k.strip(), ctx)] = self._eval_expr(v.strip(), ctx)
                return d
            return {self._eval_expr(x, ctx) for x in items if x.strip()}

        if expr.startswith("(") and expr.endswith(")"):
            inner = expr[1:-1].strip()
            if not inner: return ()
            parts = self._split_smart(inner)
            if len(parts) > 1: return tuple(self._eval_expr(p, ctx) for p in parts)
            return self._eval_expr(inner, ctx)

        if expr.startswith("[") and expr.endswith("]"):
            inner = expr[1:-1].strip()
            if not inner: return []
            return [self._eval_expr(p, ctx) for p in self._split_smart(inner)]

        if expr.startswith(("0x", "0X")):
            try: return int(expr, 16)
            except Exception: pass
        if expr.startswith(("0b", "0B")):
            try: return int(expr, 2)
            except Exception: pass
        if expr.startswith(("0o", "0O")):
            try: return int(expr, 8)
            except Exception: pass
        try: return int(expr)
        except ValueError: pass
        try: return float(expr)
        except ValueError: pass

        for op_word, op_fn in [(" and ", lambda l, r: l and r), (" or ", lambda l, r: l or r),
                                (" و ", lambda l, r: l and r), (" او ", lambda l, r: l or r),
                                (" أو ", lambda l, r: l or r)]:
            idx = self._find_op(expr, op_word)
            if idx != -1:
                return op_fn(self._eval_expr(expr[:idx], ctx), self._eval_expr(expr[idx + len(op_word):], ctx))

        if expr.startswith("not ") or expr.startswith("ليس "):
            prefix = "not " if expr.startswith("not ") else "ليس "
            return not self._eval_expr(expr[len(prefix):], ctx)

        for op_word, negate in [(" not in ", True), (" in ", False), (" ليس في ", True), (" ليس_في ", True)]:
            idx = self._find_op(expr, op_word)
            if idx != -1:
                lv, rv = self._eval_expr(expr[:idx], ctx), self._eval_expr(expr[idx + len(op_word):], ctx)
                try: r = lv in rv; return not r if negate else r
                except Exception: return False

        m_idx = self._match_indexing(expr)
        if m_idx:
            target, idx_str = m_idx
            try:
                obj = self._eval_expr(target, ctx)
                if ":" in idx_str:
                    ps = idx_str.split(":")
                    s = int(self._eval_expr(ps[0], ctx)) if ps[0].strip() else None
                    e = int(self._eval_expr(ps[1], ctx)) if len(ps) > 1 and ps[1].strip() else None
                    st = int(self._eval_expr(ps[2], ctx)) if len(ps) > 2 and ps[2].strip() else None
                    return obj[slice(s, e, st)]
                return obj[self._eval_expr(idx_str, ctx)]
            except Exception as e:
                print(f"[فهرسة]: {e}"); return None

        m_meth = self._match_method_call(expr)
        if m_meth:
            tstr, method, astr = m_meth
            try:
                obj = self._eval_expr(tstr, ctx)
                return self._call_method(obj, method, astr, ctx)
            except Exception as e:
                print(f"[method]: {e}"); return None

        m_inst = re.match(rf'^({self.IDENT})\s*\((.*)\)\s*$', expr, re.DOTALL)
        if m_inst:
            name, raw_args = m_inst.group(1), m_inst.group(2)
            if name in self.classes: return self._instantiate(name, raw_args, ctx)
            if name in self.functions: return self._invoke_function(name, raw_args, ctx)
            canon = self.aliases.get(name, name)
            if canon in self.core_cmds: return self.core_cmds[canon](raw_args, ctx)

        if "." in expr and not expr.endswith(")"):
            m_attr = re.match(rf'^(.+)\.({self.IDENT})$', expr)
            if m_attr:
                obj = self._eval_expr(m_attr.group(1), ctx)
                attr = m_attr.group(2)
                if isinstance(obj, Instance): return obj.get_attr(attr)
                if isinstance(obj, ClassObj):
                    m = obj.find_method(attr)
                    if m: return ("__bound_class__", obj, attr)
                    a = obj.find_attr(attr)
                    if a is not None: return a

        try:
            if expr in ctx: return ctx.lookup(expr) if isinstance(ctx, Env) else ctx[expr]
        except Exception: pass

        try:
            OverCaulShield.validate_text(expr)
            return OverCaulShield.safe_arithmetic(expr)
        except Exception: return expr

    def _match_ternary(self, expr):
        i, q, depth = 0, None, 0
        if_idx = -1
        while i < len(expr):
            c = expr[i]
            if q:
                if c == q and (i == 0 or expr[i - 1] != '\\'): q = None
            elif c in ('"', "'"): q = c
            elif c in "([{": depth += 1
            elif c in ")]}": depth -= 1
            elif depth == 0:
                if expr[i:i + 4] == " if ": if_idx = i; break
                if expr[i:i + 5] == " اذا ": if_idx = i; break
                if expr[i:i + 5] == " إذا ": if_idx = i; break
            i += 1
        if if_idx == -1: return None
        rest = expr[if_idx:]
        else_idx = self._find_op(rest, " else ")
        else_word = " else "
        if else_idx == -1:
            else_idx = self._find_op(rest, " والا ")
            else_word = " والا "
            if else_idx == -1: return None
        if_word = " if " if rest.startswith(" if ") else (" اذا " if rest.startswith(" اذا ") else " إذا ")
        return (expr[:if_idx], rest[len(if_word):else_idx], rest[else_idx + len(else_word):])

    def _match_indexing(self, expr):
        if not expr.endswith("]"): return None
        depth = 0
        for i in range(len(expr) - 1, -1, -1):
            if expr[i] == "]": depth += 1
            elif expr[i] == "[":
                depth -= 1
                if depth == 0:
                    target = expr[:i].strip()
                    if target: return (target, expr[i + 1:-1])
                    return None
        return None

    def _match_method_call(self, expr):
        if not expr.endswith(")"): return None
        depth = 0
        for i in range(len(expr) - 1, -1, -1):
            if expr[i] == ")": depth += 1
            elif expr[i] == "(":
                depth -= 1
                if depth == 0:
                    before = expr[:i]
                    astr = expr[i + 1:-1]
                    m = re.match(r'(.+)\.([^\W\d_]\w*)\s*$', before)
                    if m: return (m.group(1).strip(), m.group(2), astr)
                    return None
        return None

    def _try_comprehension(self, expr, ctx):
        if not ((expr.startswith("[") and expr.endswith("]")) or
                (expr.startswith("{") and expr.endswith("}"))):
            return None, False
        opener = expr[0]
        inner = expr[1:-1]
        positions, sf = [], 0
        while True:
            rest = inner[sf:]
            idx = self._find_op(rest, " for ")
            word = " for "
            if idx == -1: idx = self._find_op(rest, " لكل "); word = " لكل "
            if idx == -1: break
            positions.append((sf + idx, len(word)))
            sf = sf + idx + len(word)
        if not positions: return None, False
        expr_part = inner[:positions[0][0]].strip()
        clauses = []
        for k, (pstart, wlen) in enumerate(positions):
            pend = positions[k + 1][0] if k + 1 < len(positions) else len(inner)
            ct = inner[pstart + wlen:pend].strip()
            if_idx = self._find_op(ct, " if ")
            if_word = " if "
            if if_idx == -1: if_idx = self._find_op(ct, " اذا "); if_word = " اذا "
            if if_idx == -1: if_idx = self._find_op(ct, " إذا "); if_word = " إذا "
            if if_idx != -1:
                iter_part = ct[:if_idx].strip()
                cond_part = ct[if_idx + len(if_word):].strip()
            else:
                iter_part, cond_part = ct, None
            m = re.match(rf'^({self.IDENT}(?:\s*,\s*{self.IDENT})*)\s+(?:in|في)\s+(.+)$', iter_part, re.DOTALL)
            if not m: return None, False
            clauses.append((m.group(1), m.group(2), cond_part))
        results = []
        def recurse(ci, env):
            if ci >= len(clauses):
                if opener == "[":
                    results.append(self._eval_expr(expr_part, env))
                else:
                    if ":" in expr_part and not expr_part.startswith("{"):
                        ks, vs = expr_part.split(":", 1)
                        results.append((self._eval_expr(ks.strip(), env), self._eval_expr(vs.strip(), env)))
                    else: results.append(self._eval_expr(expr_part, env))
                return
            vs, istr, cp = clauses[ci]
            try: itg = self._eval_expr(istr, env)
            except Exception: return
            for item in itg:
                ne = Env(parent=env)
                if "," in vs:
                    try:
                        for v, val in zip([v.strip() for v in vs.split(",")], item): ne[v] = val
                    except TypeError: continue
                else: ne[vs] = item
                if cp and not self._eval_condition(cp, ne): continue
                recurse(ci + 1, ne)
        recurse(0, ctx)
        if opener == "{":
            if results and isinstance(results[0], tuple) and len(results[0]) == 2: return dict(results), True
            return set(results), True
        return results, True

    def _eval_condition(self, cond, ctx=None):
        if ctx is None: ctx = self.memory
        cond = cond.strip().rstrip(":").strip()
        if not cond: return False
        for op_word, op_fn in [(" and ", lambda l, r: l and r), (" or ", lambda l, r: l or r),
                                (" و ", lambda l, r: l and r), (" او ", lambda l, r: l or r)]:
            idx = self._find_op(cond, op_word)
            if idx != -1:
                return op_fn(self._eval_condition(cond[:idx], ctx), self._eval_condition(cond[idx + len(op_word):], ctx))
        if cond.startswith("not ") or cond.startswith("ليس "):
            prefix = "not " if cond.startswith("not ") else "ليس "
            return not self._eval_condition(cond[len(prefix):], ctx)
        for op_word in (" not in ", " in "):
            idx = self._find_op(cond, op_word)
            if idx != -1:
                try:
                    lv, rv = self._eval_expr(cond[:idx], ctx), self._eval_expr(cond[idx + len(op_word):], ctx)
                    r = lv in rv
                    return (not r) if op_word.strip() == "not in" else r
                except Exception: return False
        for op_str, fn in [(">=", operator.ge), ("<=", operator.le), ("==", operator.eq),
                            ("!=", operator.ne), (">", operator.gt), ("<", operator.lt)]:
            idx = self._find_op(cond, op_str)
            if idx != -1:
                try:
                    return bool(fn(self._eval_expr(cond[:idx], ctx), self._eval_expr(cond[idx + len(op_str):], ctx)))
                except Exception: return False
        return bool(self._eval_expr(cond, ctx))

    def _call_method(self, obj, method, astr, ctx):
        if isinstance(obj, str) and obj in ("math", "random", "time", "json", "re", "os", "رياضيات", "عشوائي", "وقت"):
            r = self._call_stdlib(obj, method, astr, ctx)
            if r is not None: return r
        if isinstance(obj, ClassObj):
            m = obj.find_method(method)
            if m:
                ps, body, cl = m
                local = Env(parent=cl)
                av = [self._eval_expr(a, ctx) for a in self._split_smart(astr) if a.strip()]
                if av and isinstance(av[0], Instance):
                    local["self"] = av[0]
                    for p, v in zip(ps, av[1:]): local[p] = v
                else:
                    for p, v in zip(ps, av): local[p] = v
                self._call_depth += 1
                try: return self._execute(body, local)
                except _ReturnSignal as sig: return sig.value
                finally: self._call_depth -= 1
            raise AttributeError(f"'{obj.name}' لا يملك '{method}'")
        if isinstance(obj, Instance):
            m = obj.cls.find_method(method)
            if m:
                ps, body, cl = m
                local = Env(parent=cl)
                local["self"] = obj
                av = [self._eval_expr(a, ctx) for a in self._split_smart(astr) if a.strip()]
                for p, v in zip(ps, av): local[p] = v
                self._call_depth += 1
                try: return self._execute(body, local)
                except _ReturnSignal as sig: return sig.value
                finally: self._call_depth -= 1
            if method in obj.attrs:
                v = obj.attrs[method]
                if callable(v):
                    av = [self._eval_expr(a, ctx) for a in self._split_smart(astr) if a.strip()]
                    return v(*av)
            raise AttributeError(f"'{obj.cls.name}' لا يدعم '{method}'")

        args = [self._eval_expr(a, ctx) for a in self._split_smart(astr) if a.strip()]

        if isinstance(obj, str):
            if method == "upper": return obj.upper()
            if method == "lower": return obj.lower()
            if method == "strip": return obj.strip()
            if method == "lstrip": return obj.lstrip()
            if method == "rstrip": return obj.rstrip()
            if method == "split": return obj.split(*args) if args else obj.split()
            if method == "replace" and len(args) >= 2: return obj.replace(str(args[0]), str(args[1]))
            if method == "startswith": return obj.startswith(str(args[0]))
            if method == "endswith": return obj.endswith(str(args[0]))
            if method == "find": return obj.find(str(args[0]))
            if method == "count": return obj.count(str(args[0]))
            if method == "title": return obj.title()
            if method == "capitalize": return obj.capitalize()
            if method == "isdigit": return obj.isdigit()
            if method == "isalpha": return obj.isalpha()
            if method == "isalnum": return obj.isalnum()
            if method == "join" and args:
                return obj.join(str(x) for x in args[0]) if isinstance(args[0], list) else obj

        if isinstance(obj, list):
            if method == "append" and args: obj.append(args[0]); return obj
            if method == "pop": return obj.pop(int(args[0])) if args else obj.pop()
            if method == "sort": obj.sort(); return obj
            if method == "reverse": obj.reverse(); return obj
            if method == "index" and args:
                try: return obj.index(args[0])
                except Exception: return -1
            if method == "count" and args: return obj.count(args[0])
            if method == "extend" and args and isinstance(args[0], list):
                obj.extend(args[0]); return obj
            if method == "insert" and len(args) >= 2:
                obj.insert(int(args[0]), args[1]); return obj
            if method == "remove" and args:
                try: obj.remove(args[0])
                except Exception: pass
                return obj
            if method == "clear": obj.clear(); return obj
            if method == "copy": return obj.copy()

        if isinstance(obj, dict):
            if method == "keys": return list(obj.keys())
            if method == "values": return list(obj.values())
            if method == "items": return list(obj.items())
            if method == "get" and args:
                return obj.get(args[0], args[1] if len(args) > 1 else None)
            if method == "pop" and args:
                return obj.pop(args[0], args[1] if len(args) > 1 else None)
            if method == "update" and args and isinstance(args[0], dict):
                obj.update(args[0]); return obj
            if method == "clear": obj.clear(); return obj
            if method == "copy": return obj.copy()

        if isinstance(obj, set):
            if method == "add" and args: obj.add(args[0]); return obj
            if method == "remove" and args:
                try: obj.remove(args[0])
                except Exception: pass
                return obj
            if method == "union" and args: return obj.union(*args)
            if method == "intersection" and args: return obj.intersection(*args)
            if method == "difference" and args: return obj.difference(*args)

        if hasattr(obj, method) and callable(getattr(obj, method)):
            return getattr(obj, method)(*args)
        raise AttributeError(f"'{type(obj).__name__}' لا يدعم '{method}'")

    def _call_stdlib(self, mod, fn, astr, ctx):
        args = [self._eval_expr(a, ctx) for a in self._split_smart(astr) if a.strip()]
        try:
            if mod in ("math", "رياضيات"):
                import math as _m
                return getattr(_m, fn)(*args) if hasattr(_m, fn) and callable(getattr(_m, fn)) else getattr(_m, fn, None)
            if mod in ("random", "عشوائي"):
                if fn == "random": return random.random()
                if fn == "randint" and len(args) >= 2: return random.randint(int(args[0]), int(args[1]))
                if fn == "choice" and args: return random.choice(args[0])
                if fn == "shuffle" and args: random.shuffle(args[0]); return args[0]
            if mod in ("time", "وقت"):
                if fn == "time": return time.time()
                if fn == "sleep" and args: time.sleep(float(args[0])); return None
            if mod == "json":
                if fn == "dumps" and args: return json.dumps(args[0], ensure_ascii=False)
                if fn == "loads" and args:
                    try: return json.loads(args[0])
                    except Exception: return None
            if mod == "re":
                if fn == "match" and len(args) >= 2:
                    m = re.match(args[0], args[1]); return m.group(0) if m else None
                if fn == "search" and len(args) >= 2:
                    m = re.search(args[0], args[1]); return m.group(0) if m else None
                if fn == "findall" and len(args) >= 2: return re.findall(args[0], args[1])
            if mod == "os":
                if fn == "getcwd": return os.getcwd()
                if fn == "listdir": return os.listdir(args[0] if args else ".")
                if fn == "path_exists" and args: return os.path.exists(args[0])
        except Exception: return None
        return None

    def _cmd_print(self, args, ctx):
        text = args.strip()
        if not text: print(); return ""
        val = self._eval_expr(text, ctx)
        s = self._expand_vars(self._to_str(val, ctx), ctx)
        print(s); return s

    def _cmd_repeat(self, args, ctx):
        try:
            n = int(self._eval_expr(args.strip().rstrip(":"), ctx))
            if n > OverCaulShield.MAX_LOOP: raise MemoryError("درع: تجاوز حد التكرار.")
            return n
        except MemoryError: raise
        except Exception: return 0

    def _cmd_func(self, args, ctx):
        m = re.match(rf'({self.IDENT})\s*\((.*?)\)\s*:?\s*(.*)', args.strip(), re.DOTALL)
        if not m: return False
        name, params, body = m.groups()
        pl = [p.strip() for p in params.split(",") if p.strip() and p.strip() != "self"]
        self.functions[name] = (pl, body.strip(), ctx)
        return True

    def _cmd_call(self, args, ctx):
        m = re.match(rf'({self.IDENT})\s*\((.*?)\)\s*$', args.strip())
        if not m: return False
        return self._invoke_function(m.group(1), m.group(2), ctx)

    def _invoke_function(self, name, raw_args, ctx):
        if name not in self.functions: raise NameError(f"الدالة '{name}' غير معرّفة.")
        if self._call_depth >= OverCaulShield.MAX_RECURSION:
            raise RecursionError("درع: تجاوز عمق التكرار.")
        ps, body, cl = self.functions[name]
        le = Env(parent=cl if cl else ctx)
        vs = [self._eval_expr(a, ctx) for a in self._split_smart(raw_args) if a.strip()]
        for p, v in zip(ps, vs): le[p] = v
        self._call_depth += 1
        try: return self._execute(body, le)
        except _ReturnSignal as sig: return sig.value
        finally: self._call_depth -= 1

    def _cmd_list(self, args, ctx):
        args = args.strip()
        m = re.match(rf'({self.IDENT})\s*=\s*(.*)', args, re.DOTALL)
        if m:
            n, it = m.groups()
            p = [self._eval_expr(x, ctx) for x in self._split_smart(it) if x.strip()]
            ctx[n] = p; return p
        if args.startswith("(") and args.endswith(")"): args = args[1:-1].strip()
        if not args: return []
        v = self._eval_expr(args, ctx)
        if isinstance(v, (list, tuple, set, str, dict)): return list(v)
        return [v]

    def _cmd_find(self, args, ctx):
        m = re.match(r'في\s+(\S+)\s+يحتوي\s+(.*)', args.strip())
        if not m: return False
        arr = ctx.get(m.group(1), [])
        if not isinstance(arr, list): return False
        needle = m.group(2).strip().strip('"').strip("'")
        matches = [x for x in arr if needle in str(x)]
        for item in matches: print(f"  ✓ {item}")
        return matches

    def _cmd_save(self, args, ctx):
        p = args.strip().strip('"').strip("'")
        if not p: return False
        if p.startswith("/") or ".." in p:
            print("[درع] مسار محظور."); return False
        with open(p, "w", encoding="utf-8") as f:
            json.dump(dict(ctx), f, ensure_ascii=False, indent=2, default=str)
        return True

    def _cmd_load(self, args, ctx):
        p = args.strip().strip('"').strip("'")
        if not p or not os.path.isfile(p): return False
        with open(p, "r", encoding="utf-8") as f: data = json.load(f)
        if isinstance(data, dict): ctx.update(data)
        return True

    def _cmd_import(self, args, ctx):
        p = args.strip().strip('"').strip("'")
        if not p: return False
        for cand in [p, p + ".oc", p + ".overcaul"]:
            if os.path.isfile(cand):
                with open(cand, "r", encoding="utf-8") as f: self._execute(f.read(), ctx)
                return True
        print(f"[استيراد] لم أجد '{p}'."); return False

    def _cmd_parallel(self, args, ctx):
        tasks = []
        for i, part in enumerate(self._split_smart(args, ";")):
            part = part.strip()
            if not part: continue
            m = re.match(r'([^\s:]+)\s*:\s*(.*)', part, re.DOTALL)
            if m: tasks.append((m.group(1).strip(), m.group(2).strip(), f"par_{i}"))
        if not tasks: return None
        snap = dict(ctx)
        results = self.bridge.run_parallel(tasks, snap)
        with self.lock:
            for sid, data in results.items():
                if data["out"]: print(data["out"])
                for k, v in data["synced"].items():
                    if k not in snap or snap[k] != v: ctx[k] = v
        return results

    def _cmd_register(self, args, ctx):
        tokens = self._split_args(args)
        if len(tokens) < 3: return False
        ns = [n.strip() for n in tokens[0].strip('"').strip("'").split("|") if n.strip()]
        if not ns: return False
        lang = tokens[1].strip('"').strip("'")
        code = tokens[2].strip('"').strip("'")
        def _h(_args, _ctx, _lang=lang, _code=code, _name=ns[0]):
            out, synced = self.bridge.run_embedded(_lang, _code, dict(_ctx), f"ext_{_name}")
            if out: print(out)
            _ctx.update(synced); return synced
        self.extensions.register(ns[0], _h, aliases=ns[1:] or None)
        print(f"[توسعة] سُجّلت: {', '.join(ns)}")
        return True

    def _cmd_route(self, args, ctx):
        tokens = self._split_args(args)
        if len(tokens) < 2: return False
        path = tokens[0].strip('"').strip("'")
        hn = tokens[1].strip('"').strip("'")
        method = tokens[2].strip().upper() if len(tokens) > 2 else None
        def _h(req, _fn=hn):
            saved = {}
            try:
                for k, v in [("__req__", req), ("__method__", req.method), ("__path__", req.path),
                             ("__query__", req.query), ("__body__", req.body),
                             ("__headers__", req.headers), ("__params__", req.params)]:
                    if k in self.memory: saved[k] = self.memory[k]
                    self.memory[k] = v
                if _fn in self.functions:
                    result = self._invoke_function(_fn, "", self.memory)
                    if isinstance(result, WebResponse): return result
                    if isinstance(result, (dict, list)):
                        return WebResponse(json.dumps(result, ensure_ascii=False), 200, "application/json; charset=utf-8")
                    return WebResponse(str(result))
                return WebResponse(f"Handler '{_fn}' not found", 500)
            finally:
                for k, v in saved.items(): self.memory[k] = v
        self.web.route(path, _h, method)
        m_str = f" [{method}]" if method else ""
        print(f"[مسار] {m_str} {path} -> {hn}")
        return True

    def _cmd_serve(self, args, ctx):
        tokens = self._split_args(args)
        host, port, bg = "127.0.0.1", 8080, False
        for tok in tokens:
            t = tok.strip('"').strip("'")
            if t.lower() in ("background", "خلفي", "خلفية"): bg = True
            elif "." in t or t in ("localhost",): host = t
            elif t.isdigit(): port = int(t)
            else: host = t
        if host == "0.0.0.0":
            print("[درع] 0.0.0.0 محظور — يُستخدم 127.0.0.1.")
            host = "127.0.0.1"
        self._start_server(host, port, bg)
        return True

    def _cmd_stop_serve(self, args, ctx):
        if self.web._server:
            try:
                self.web._server.shutdown()
                self.web._server.server_close()
            except Exception: pass
            self.web._running = False
            print("[OverCaul Web] تم الإيقاف.")
        else: print("[OverCaul Web] لا خادم يعمل.")
        return True

    def _start_server(self, host, port, bg=False):
        from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
        from urllib.parse import urlparse, parse_qs
        engine = self

        class H(BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"
            def _proc(self, method):
                parsed = urlparse(self.path)
                path = parsed.path
                query = {k: v[0] if len(v) == 1 else v for k, v in parse_qs(parsed.query).items()}
                body = ""
                if method in ("POST", "PUT", "PATCH"):
                    length = int(self.headers.get("Content-Length", 0))
                    if length: body = self.rfile.read(length).decode("utf-8", errors="replace")
                headers = dict(self.headers)
                handler, params = engine.web.match(method, path)
                if not handler:
                    self._send(WebResponse("404 - Not Found", 404)); return
                req = WebRequest(method, path, query, body, headers, params)
                try:
                    result = handler(req)
                    if isinstance(result, WebResponse): self._send(result)
                    elif isinstance(result, (dict, list)):
                        self._send(WebResponse(json.dumps(result, ensure_ascii=False), 200, "application/json; charset=utf-8"))
                    else: self._send(WebResponse(str(result)))
                except Exception as e:
                    self._send(WebResponse(f"500: {e}", 500))
            def _send(self, resp):
                body = resp.body
                bb = body if isinstance(body, bytes) else body.encode("utf-8")
                self.send_response(resp.status)
                self.send_header("Content-Type", resp.content_type)
                self.send_header("Content-Length", str(len(bb)))
                self.send_header("Server", "OverCaul-Pro/10.0")
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, DELETE, PATCH, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "Content-Type, Authorization")
                for k, v in resp.headers.items(): self.send_header(k, v)
                self.end_headers()
                self.wfile.write(bb)
            def do_GET(self): self._proc("GET")
            def do_POST(self): self._proc("POST")
            def do_PUT(self): self._proc("PUT")
            def do_DELETE(self): self._proc("DELETE")
            def do_PATCH(self): self._proc("PATCH")
            def do_OPTIONS(self):
                self.send_response(200)
                self.send_header("Access-Control-Allow-Origin", "*")
                self.send_header("Access-Control-Allow-Methods", "GET, POST, PUT, DELETE, PATCH, OPTIONS")
                self.send_header("Access-Control-Allow-Headers", "*")
                self.send_header("Content-Length", "0")
                self.end_headers()
            def log_message(self, fmt, *args): pass

        try: server = ThreadingHTTPServer((host, port), H)
        except OSError as e:
            print(f"[OverCaul Web] فشل الربط على {host}:{port} — {e}"); return
        self.web._server = server
        if bg:
            self.web._thread = threading.Thread(target=server.serve_forever, daemon=True)
            self.web._thread.start()
            self.web._running = True
            print(f"[OverCaul Web] http://{host}:{port} (يعمل في الخلفية)")
        else:
            print(f"[OverCaul Web] http://{host}:{port} (Ctrl+C للإيقاف)")
            self.web._running = True
            try: server.serve_forever()
            except KeyboardInterrupt: print("\n[OverCaul Web] تم الإيقاف.")
            finally: server.server_close(); self.web._running = False

    def _b_len(self, args, ctx):
        v = self._eval_expr(args.strip(), ctx)
        if isinstance(v, Instance):
            m = v.cls.find_method("__len__")
            if m:
                ps, body, cl = m
                local = Env(parent=cl); local["self"] = v
                self._call_depth += 1
                try: return self._execute(body, local)
                except _ReturnSignal as sig: return sig.value
                finally: self._call_depth -= 1
        try: return len(v)
        except Exception: return 0

    def _b_type(self, args, ctx):
        v = self._eval_expr(args.strip(), ctx)
        return v.cls.name if isinstance(v, Instance) else type(v).__name__

    def _b_range(self, args, ctx):
        ps = self._split_smart(args)
        try:
            nums = [int(self._eval_expr(p, ctx)) for p in ps]
            if len(nums) == 1: return list(range(nums[0]))
            if len(nums) == 2: return list(range(nums[0], nums[1]))
            if len(nums) == 3: return list(range(nums[0], nums[1], nums[2]))
        except Exception: pass
        return []

    def _b_abs(self, args, ctx):
        try: return abs(self._eval_expr(args.strip(), ctx))
        except Exception: return 0

    def _b_min(self, args, ctx):
        vs = [self._eval_expr(p, ctx) for p in self._split_smart(args)]
        try: return min(vs)
        except Exception: return None

    def _b_max(self, args, ctx):
        vs = [self._eval_expr(p, ctx) for p in self._split_smart(args)]
        try: return max(vs)
        except Exception: return None

    def _b_sum(self, args, ctx):
        try: return sum(self._eval_expr(args.strip(), ctx))
        except Exception: return 0

    def _b_str(self, args, ctx): return self._to_str(self._eval_expr(args.strip(), ctx), ctx)

    def _b_int(self, args, ctx):
        try: return int(self._eval_expr(args.strip(), ctx))
        except Exception: return 0

    def _b_float(self, args, ctx):
        try: return float(self._eval_expr(args.strip(), ctx))
        except Exception: return 0.0

    def _b_bool(self, args, ctx): return bool(self._eval_expr(args.strip(), ctx))

    def _b_input(self, args, ctx):
        try: return input(self._expand_vars(args.strip().strip('"').strip("'"), ctx))
        except Exception: return ""

    def _b_sorted(self, args, ctx):
        try: return sorted(self._eval_expr(args.strip(), ctx))
        except Exception: return []

    def _b_reversed(self, args, ctx):
        try: return list(reversed(self._eval_expr(args.strip(), ctx)))
        except Exception: return []

    def _b_round(self, args, ctx):
        ps = self._split_smart(args)
        try:
            if len(ps) == 1: return round(self._eval_expr(ps[0], ctx))
            return round(self._eval_expr(ps[0], ctx), int(self._eval_expr(ps[1], ctx)))
        except Exception: return 0

    def _b_any(self, args, ctx):
        try: return any(self._eval_expr(args.strip(), ctx))
        except Exception: return False

    def _b_all(self, args, ctx):
        try: return all(self._eval_expr(args.strip(), ctx))
        except Exception: return True

    def _b_dict(self, args, ctx):
        args = args.strip()
        if args.startswith("(") and args.endswith(")"): args = args[1:-1].strip()
        if not args: return {}
        try: return dict(self._eval_expr(args, ctx))
        except Exception: return {}

    def _b_set(self, args, ctx):
        args = args.strip()
        if args.startswith("(") and args.endswith(")"): args = args[1:-1].strip()
        if not args: return set()
        try: return set(self._eval_expr(args, ctx))
        except Exception: return set()

    def _b_tuple(self, args, ctx):
        args = args.strip()
        if args.startswith("(") and args.endswith(")"): args = args[1:-1].strip()
        if not args: return ()
        try: return tuple(self._eval_expr(args, ctx))
        except Exception: return ()

    def _b_map(self, args, ctx):
        ps = self._split_smart(args)
        if len(ps) < 2: return []
        fn = ps[0].strip(); it = self._eval_expr(ps[1], ctx)
        return [self._invoke_function(fn, str(item), ctx) for item in it if fn in self.functions]

    def _b_filter(self, args, ctx):
        ps = self._split_smart(args)
        if len(ps) < 2: return []
        fn = ps[0].strip(); it = self._eval_expr(ps[1], ctx)
        return [item for item in it if fn in self.functions and self._invoke_function(fn, str(item), ctx)]

    def _b_open(self, args, ctx):
        ps = self._split_smart(args)
        if not ps: return None
        p = self._eval_expr(ps[0], ctx)
        m = self._eval_expr(ps[1], ctx) if len(ps) > 1 else "r"
        try: return open(p, m, encoding="utf-8")
        except Exception as e: print(f"[open]: {e}"); return None

    def _b_isinstance(self, args, ctx):
        ps = self._split_smart(args)
        if len(ps) < 2: return False
        obj = self._eval_expr(ps[0], ctx)
        cn = ps[1].strip()
        if isinstance(obj, Instance): return obj.cls.name == cn
        return type(obj).__name__ == cn

    def _b_web_response(self, args, ctx):
        ps = self._split_smart(args)
        if not ps: return WebResponse("")
        b = self._eval_expr(ps[0], ctx)
        s = int(self._eval_expr(ps[1], ctx)) if len(ps) > 1 else 200
        ct = str(self._eval_expr(ps[2], ctx)) if len(ps) > 2 else "text/html; charset=utf-8"
        return WebResponse(str(b), s, ct)

    def _b_web_json(self, args, ctx):
        o = self._eval_expr(args.strip(), ctx)
        return WebResponse(json.dumps(o, ensure_ascii=False), 200, "application/json; charset=utf-8")

    def _b_web_static(self, args, ctx):
        ts = self._split_args(args)
        if len(ts) < 2: return False
        url = ts[0].strip('"').strip("'")
        fp = ts[1].strip('"').strip("'")
        absp = os.path.abspath(fp)
        def _h(req, _fp=absp):
            if not os.path.isfile(_fp): return WebResponse("File not found", 404)
            ext = os.path.splitext(_fp)[1].lower()
            cm = {".html":"text/html; charset=utf-8",".htm":"text/html; charset=utf-8",
                  ".css":"text/css",".js":"application/javascript",".json":"application/json",
                  ".png":"image/png",".jpg":"image/jpeg",".jpeg":"image/jpeg",".gif":"image/gif",
                  ".svg":"image/svg+xml",".pdf":"application/pdf",".txt":"text/plain; charset=utf-8"}
            ct = cm.get(ext, "application/octet-stream")
            try:
                if ext in {".html",".htm",".css",".js",".json",".txt",".svg",".xml",".md"}:
                    with open(_fp, "r", encoding="utf-8") as f: b = f.read()
                else:
                    with open(_fp, "rb") as f: b = f.read()
                return WebResponse(b, 200, ct)
            except Exception as e: return WebResponse(f"Error: {e}", 500)
        self.web.route(url, _h)
        print(f"[ثابت] {url} -> {fp}")
        return True

    def _b_wait(self, args, ctx):
        try: time.sleep(float(self._eval_expr(args.strip(), ctx)))
        except Exception: pass
        return None

    def _collect_block(self, lines, i):
        block = []
        while i < len(lines):
            line = lines[i]
            if not line.strip():
                j = i + 1
                while j < len(lines) and not lines[j].strip(): j += 1
                if j < len(lines) and (lines[j].startswith(" ") or lines[j].startswith("\t")):
                    block.append(line); i += 1; continue
                break
            if line.startswith(" ") or line.startswith("\t"):
                block.append(line); i += 1
            else: break
        return (textwrap.dedent("\n".join(block)) if block else "", i)

    def _skip_empty(self, lines, i):
        while i < len(lines):
            s = lines[i].strip()
            if not s or s.startswith("#") or s.startswith("//"): i += 1; continue
            break
        return i

    def _execute(self, code, ctx=None):
        if ctx is None: ctx = self.memory
        code = self._preprocess_semicolons(code)
        lines = code.splitlines()
        i, result = 0, None

        while i < len(lines):
            raw = lines[i]
            line_num = i + 1
            i += 1
            line = raw.strip()
            if not line or line.startswith("@code"): continue

            try:
                m_lang = re.match(r'(?:في|in)\s+([^\s:]+)\s*:\s*$', line)
                if m_lang:
                    block, i = self._collect_block(lines, i)
                    out, synced = self.bridge.run_embedded(m_lang.group(1), block, dict(ctx), f"blk_{i}")
                    if out: print(out)
                    ctx.update(synced); continue

                detected = LanguageDetector.detect(line)
                if detected and detected not in ("python", "python3") and not re.match(rf'^{self.IDENT}\s*=', line) and not line.startswith(("print","echo","اطبع","اظهر")):
                    bl = [line]
                    while i < len(lines) and (lines[i].startswith(" ") or lines[i].startswith("\t")):
                        bl.append(lines[i]); i += 1
                    block = textwrap.dedent("\n".join(bl))
                    out, synced = self.bridge.run_embedded(detected, block, dict(ctx), f"auto_{i}")
                    if out: print(out)
                    ctx.update(synced); continue

                tokens = line.split(None, 1)
                head = tokens[0]
                rest = tokens[1] if len(tokens) > 1 else ""
                canon = self.aliases.get(head, head)

                if canon == "if": i = self._exec_if_chain(lines, i, rest, ctx); continue
                if canon == "while": i = self._exec_while(lines, i, rest, ctx); continue
                if canon == "for": i = self._exec_for(lines, i, rest, ctx); continue
                if canon == "try": i = self._exec_try(lines, i, ctx); continue
                if canon == "with": i = self._exec_with(lines, i, rest, ctx); continue
                if canon == "match": i = self._exec_match(lines, i, rest, ctx); continue
                if canon == "return": raise _ReturnSignal(self._eval_expr(rest, ctx) if rest.strip() else None)
                if canon == "break": raise _BreakSignal()
                if canon == "continue": raise _ContinueSignal()
                if canon == "class": i = self._exec_class(lines, i, rest, ctx); continue
                if canon == "func":
                    body, i = self._collect_block(lines, i)
                    if body:
                        rs = rest.rstrip()
                        combined = f"{rs}\n{body}" if rs.endswith(":") else f"{rs}: {body}"
                        self._cmd_func(combined, ctx)
                    else: self._cmd_func(rest, ctx)
                    continue

                if re.match(rf'^{self.IDENT}\s*\(', line):
                    try: result = self._eval_expr(line, ctx)
                    except Exception as e: print(f"[OverCaul خطأ سطر {line_num}]: {e}")
                    continue

                m_attr = re.match(rf'^(.+?)\.({self.IDENT})\s*=\s*(.+)$', line)
                if m_attr:
                    oe, an, ve = m_attr.groups()
                    obj = self._eval_expr(oe.strip(), ctx)
                    val = self._eval_expr(ve.strip(), ctx)
                    if isinstance(obj, Instance): obj.set_attr(an, val); result = val; continue
                    print(f"[OverCaul خطأ سطر {line_num}]: لا يمكن الإسناد إلى '{an}'.")
                    continue

                m_nc = re.match(rf'^({self.IDENT})\s*\?\?=\s*(.+)$', line)
                if m_nc:
                    n, r = m_nc.groups()
                    if n not in ctx or self._is_empty(ctx.get(n)): ctx[n] = self._eval_expr(r.strip(), ctx)
                    result = ctx[n]; continue

                m_multi = re.match(rf'^({self.IDENT}(?:\s*,\s*{self.IDENT})+)\s*=\s*(.+)$', line)
                if m_multi:
                    names = [n.strip() for n in m_multi.group(1).split(",")]
                    vals = [self._eval_expr(v, ctx) for v in self._split_smart(m_multi.group(2))]
                    for n, v in zip(names, vals): ctx[n] = v
                    continue

                m_aug = re.match(rf'^({self.IDENT})\s*(\+=|-=|\*=|/=|%=|\*\*=)\s*(.+)$', line)
                if m_aug:
                    n, op, r = m_aug.groups()
                    cur = ctx.get(n, 0); rv = self._eval_expr(r.strip(), ctx)
                    try:
                        if op == "+=": cur = cur + rv
                        elif op == "-=": cur = cur - rv
                        elif op == "*=": cur = cur * rv
                        elif op == "/=": cur = cur / rv if rv != 0 else 0
                        elif op == "%=": cur = cur % rv if rv != 0 else 0
                        elif op == "**=": cur = cur ** rv
                        ctx[n] = cur; result = cur
                    except Exception as e: print(f"[OverCaul خطأ سطر {line_num}]: {e}")
                    continue

                m_a = re.match(rf'^({self.IDENT})\s*=\s*(.+)$', line)
                if m_a:
                    n, r = m_a.groups()
                    v = self._eval_expr(r.strip(), ctx)
                    try: OverCaulShield.validate_value_size(v)
                    except MemoryError as e: print(f"[درع] {e}"); v = None
                    with self.lock: ctx[n] = v
                    result = v; continue

                if canon in self.core_cmds:
                    try: result = self.core_cmds[canon](rest, ctx)
                    except Exception as e: print(f"[OverCaul خطأ سطر {line_num}]: {e}")
                    continue

                if self.extensions.has(head):
                    try: result = self.extensions.get(head)(rest, ctx)
                    except Exception as e: print(f"[OverCaul خطأ سطر {line_num}]: {e}")
                    continue

                result = self._eval_expr(line, ctx)
            except (_ReturnSignal, _BreakSignal, _ContinueSignal): raise
            except Exception as e: print(f"[OverCaul خطأ سطر {line_num}]: {e}")
        return result

    def _exec_class(self, lines, i, rest, ctx):
        m = re.match(rf'({self.IDENT})(?:\s*\((.*?)\))?\s*:?\s*$', rest.strip())
        if not m: return self._collect_block(lines, i)[1]
        name = m.group(1); ps = m.group(2) or ""
        parents = []
        for pn in self._split_smart(ps):
            pn = pn.strip()
            if pn and pn in self.classes: parents.append(self.classes[pn])
        body, i = self._collect_block(lines, i)
        methods, attrs = {}, {}
        bls = body.splitlines(); j = 0
        while j < len(bls):
            ln = bls[j].strip()
            if not ln or ln.startswith("#"): j += 1; continue
            mf = re.match(rf'(?:func|دالة|داله|def)\s+({self.IDENT})\s*\((.*?)\)\s*:?\s*(.*)', ln, re.DOTALL)
            if mf:
                mn, mp, mb = mf.groups()
                mbl = [mb] if mb.strip() else []
                j += 1
                while j < len(bls) and (bls[j].startswith(" ") or bls[j].startswith("\t")):
                    mbl.append(bls[j]); j += 1
                fb = textwrap.dedent("\n".join(mbl)).strip() if mbl else ""
                prms = [p.strip() for p in mp.split(",") if p.strip()]
                if prms and prms[0] == "self": prms = prms[1:]
                methods[mn] = (prms, fb, ctx)
                continue
            ma = re.match(rf'^({self.IDENT})\s*=\s*(.+)$', ln)
            if ma:
                an, av = ma.groups()
                try: attrs[an] = self._eval_expr(av.strip(), ctx)
                except Exception: attrs[an] = None
            j += 1
        self.classes[name] = ClassObj(name, parents, methods, attrs)
        ctx[name] = self.classes[name]
        return i

    def _instantiate(self, cname, raw_args, ctx):
        cls = self.classes[cname]; inst = Instance(cls)
        init = cls.find_method("__init__") or cls.find_method("بناء")
        if init:
            ps, body, cl = init
            le = Env(parent=cl); le["self"] = inst
            av = [self._eval_expr(a, ctx) for a in self._split_smart(raw_args) if a.strip()]
            for p, v in zip(ps, av): le[p] = v
            self._call_depth += 1
            try: self._execute(body, le)
            except _ReturnSignal: pass
            finally: self._call_depth -= 1
        return inst

    def _exec_if_chain(self, lines, i, cond_str, ctx):
        cond = self._eval_condition(cond_str, ctx)
        block, i = self._collect_block(lines, i)
        if cond:
            self._execute(block, ctx)
            while True:
                i = self._skip_empty(lines, i)
                if i >= len(lines): return i
                t = lines[i].strip().split(None, 1)
                h = t[0] if t else ""
                if self.aliases.get(h, h) in ("elif", "else"):
                    _, i = self._collect_block(lines, i + 1); continue
                return i
        while True:
            i = self._skip_empty(lines, i)
            if i >= len(lines): return i
            t = lines[i].strip().split(None, 1)
            h = t[0] if t else ""; rest2 = t[1] if len(t) > 1 else ""
            c = self.aliases.get(h, h)
            if c == "elif":
                ec = self._eval_condition(rest2, ctx)
                b2, i = self._collect_block(lines, i + 1)
                if ec:
                    self._execute(b2, ctx)
                    while True:
                        i = self._skip_empty(lines, i)
                        if i >= len(lines): return i
                        t2 = lines[i].strip().split(None, 1)
                        h2 = t2[0] if t2 else ""
                        if self.aliases.get(h2, h2) in ("elif", "else"):
                            _, i = self._collect_block(lines, i + 1); continue
                        return i
                continue
            if c == "else":
                b2, i = self._collect_block(lines, i + 1); self._execute(b2, ctx); return i
            return i

    def _exec_while(self, lines, i, cond_str, ctx):
        cr = cond_str; block, i = self._collect_block(lines, i); it = 0
        while self._eval_condition(cr, ctx):
            it += 1
            if it > OverCaulShield.MAX_LOOP: print("[درع] تجاوز حد التكرار."); break
            try: self._execute(block, ctx)
            except _BreakSignal: break
            except _ContinueSignal: continue
        return i

    def _exec_for(self, lines, i, header, ctx):
        m = re.match(rf'({self.IDENT})\s+(?:في|in)\s+(.*)', header, re.DOTALL)
        if not m: return self._collect_block(lines, i)[1]
        vn = m.group(1); itg = self._eval_expr(m.group(2), ctx)
        block, i = self._collect_block(lines, i)
        try: iterator = iter(itg)
        except TypeError: return i
        for item in iterator:
            ctx[vn] = item
            try: self._execute(block, ctx)
            except _BreakSignal: break
            except _ContinueSignal: continue
        return i

    def _exec_try(self, lines, i, ctx):
        tb, i = self._collect_block(lines, i)
        hs, fb = [], None
        while True:
            i = self._skip_empty(lines, i)
            if i >= len(lines): break
            t = lines[i].strip().split(None, 1)
            h = t[0] if t else ""; rest = t[1] if len(t) > 1 else ""
            c = self.aliases.get(h, h)
            if c == "except":
                v = rest.rstrip(":").strip(); hb, i = self._collect_block(lines, i + 1)
                hs.append((v, hb)); continue
            if c == "finally":
                fb, i = self._collect_block(lines, i + 1); continue
            break
        try: self._execute(tb, ctx)
        except Exception as e:
            for v, hb in hs:
                if v: ctx[v] = str(e)
                self._execute(hb, ctx); break
        finally:
            if fb: self._execute(fb, ctx)
        return i

    def _exec_with(self, lines, i, header, ctx):
        m = re.match(r'(.+?)\s+as\s+(\S+)\s*:?\s*$', header.strip())
        if not m: m = re.match(r'(.+?)\s+كـ\s+(\S+)\s*:?\s*$', header.strip())
        if m: es, vn = m.group(1).strip(), m.group(2).strip()
        else: es, vn = header.strip().rstrip(":"), None
        block, i = self._collect_block(lines, i)
        cm = self._eval_expr(es, ctx)
        if hasattr(cm, "__enter__"):
            r = cm.__enter__()
            try:
                if vn: ctx[vn] = r
                if block: self._execute(block, ctx)
            finally:
                try: cm.__exit__(None, None, None)
                except Exception: pass
        else:
            if vn: ctx[vn] = cm
            if block: self._execute(block, ctx)
        return i

    def _exec_match(self, lines, i, expr_str, ctx):
        mv = self._eval_expr(expr_str.rstrip(":").strip(), ctx)
        block, i = self._collect_block(lines, i)
        if not block: return i
        cl = block.splitlines(); j = 0
        while j < len(cl):
            ln = cl[j].strip()
            if not ln or ln.startswith("#"): j += 1; continue
            t = ln.split(None, 1); h = t[0]; r = t[1] if len(t) > 1 else ""
            if self.aliases.get(h, h) != "case": j += 1; continue
            pf = r.rstrip(":").strip(); j += 1
            cbl = []
            while j < len(cl) and (cl[j].startswith(" ") or cl[j].startswith("\t")):
                cbl.append(cl[j]); j += 1
            cb = textwrap.dedent("\n".join(cbl)) if cbl else ""
            gc = None
            if_idx = self._find_op(pf, " if "); iw = " if "
            if if_idx == -1: if_idx = self._find_op(pf, " اذا "); iw = " اذا "
            if if_idx == -1: if_idx = self._find_op(pf, " إذا "); iw = " إذا "
            if if_idx != -1:
                gc = pf[if_idx + len(iw):].strip(); pf = pf[:if_idx].strip()
            local = Env(parent=ctx); matched = False
            for pat in self._split_smart(pf, "|"):
                if self._match_pattern(pat.strip(), mv, local, ctx):
                    matched = True; break
            if not matched: continue
            if gc and not self._eval_condition(gc, local): continue
            self._execute(cb, local); return i
        return i

    def _match_pattern(self, pattern, value, local, ctx):
        p = pattern.strip()
        if p in ("_", "اي", "أي", "default"): return True
        if p.startswith("(") and p.endswith(")"):
            inner = p[1:-1].strip()
            if not inner: return value == () or value == []
            parts = self._split_smart(inner)
            try: vals = list(value)
            except TypeError: return False
            if len(vals) != len(parts): return False
            for pt, v in zip(parts, vals):
                if not self._match_pattern(pt, v, local, ctx): return False
            return True
        if re.match(rf'^{self.IDENT}$', p):
            if p in ctx or p in self.memory:
                try:
                    if self._eval_expr(p, ctx) == value: return True
                except Exception: pass
            local[p] = value; return True
        try: return self._eval_expr(p, ctx) == value
        except Exception: return False

    def run(self, target):
        if isinstance(target, list):
            if not target: print("استخدام: python overcaul.py <file.oc>"); return
            p = target[0]
            if not os.path.isfile(p): print(f"[خطأ]: '{p}' غير موجود."); return
            with open(p, "r", encoding="utf-8") as f: code = f.read()
        elif isinstance(target, str) and os.path.isfile(target):
            with open(target, "r", encoding="utf-8") as f: code = f.read()
        else: code = str(target)
        t0 = time.perf_counter()
        try: self._execute(code, self.memory)
        except Exception as e: print(f"[OverCaul Pro خطأ تنفيذ]: {e}")
        ms = (time.perf_counter() - t0) * 1000
        print(f"\n=== [اكتمل التنفيذ في {ms:.2f} مللي ثانية] ===")

    def watch(self, filepath):
        if not os.path.isfile(filepath):
            print(f"[Hot Reload]: '{filepath}' غير موجود."); return
        print(f"=== مراقبة '{filepath}' (Ctrl+C للإيقاف) ===")
        last = 0
        try:
            while True:
                m = os.path.getmtime(filepath)
                if m != last:
                    last = m
                    os.system('cls' if os.name == 'nt' else 'clear')
                    self.run(filepath)
                time.sleep(0.5)
        except KeyboardInterrupt: print("\nتم الإيقاف.")

    def repl(self):
        print(f"مرحباً في Over Caul {self.VERSION} | 'خروج' للإنهاء.\n")
        while True:
            try:
                line = input("OverCaul Pro> ").strip()
                if line.lower() in ("exit", "quit", "خروج"): break
                if line: self._execute(line, self.memory)
            except (KeyboardInterrupt, EOFError): break


if __name__ == "__main__":
    oc = OverCaulPro()
    if len(sys.argv) > 2 and sys.argv[1] == "--watch":
        oc.watch(sys.argv[2])
    elif len(sys.argv) > 1 and sys.argv[1] == "--repl":
        oc.repl()
    elif len(sys.argv) > 1:
        oc.run(sys.argv[1:])
    else:
        demo = """
@code 1 — OOP
class Animal:
    دالة __init__(self, name):
        self.name = name
    دالة speak(self):
        ارجع "..."
    دالة __str__(self):
        ارجع "Animal: " + self.name

class Dog(Animal):
    دالة speak(self):
        ارجع self.name + " woof"

الكلب = Dog("Rex")
اطبع "{الكلب}"
اطبع "{الكلب.speak()}"

@code 2 — Comprehensions
الأرقام = [1, 2, 3, 4, 5]
المربعات = [x * x for x in الأرقام]
اطبع "المربعات: {المربعات}"
الزوجية = [x for x in الأرقام if x % 2 == 0]
اطبع "الزوجية: {الزوجية}"

@code 3 — match/case
القيمة = 15
طابق القيمة:
    حالة 1 | 2 | 3:
        اطبع "صغير"
    حالة x اذا x > 10:
        اطبع "كبير: {x}"
    حالة _:
        اطبع "أخرى"

@code 4 — try/except
حاول:
    نتيجة = 10 / 0
التقط خطأ:
    اطبع "أمسكت: {خطأ}"

@code 5 — parallel
توازي python: set("a", 1) ; python: set("b", 2)
اطبع "توازي: a={a}, b={b}"

@code 6 — register
سجل "مرحبا|hi" 'python' 'print("hello!")'
مرحبا
hi

@code 7 — ??
المستخدم = اسم_غير_معرف ?? "زائر"
اذا المستخدم == "زائر":
    اطبع "مرحباً أيها الزائر!"
والا:
    اطبع "أهلاً {المستخدم}"

@code 8 — for + break + continue
لكل رقم في range(10):
    اذا رقم == 5:
        اوقف
    اذا رقم % 2 == 0:
        استمر
    اطبع "فردي: {رقم}"
"""
        oc.run(demo)