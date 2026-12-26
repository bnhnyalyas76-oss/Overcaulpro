import io
import contextlib
from kivy.app import App
from kivy.uix.boxlayout import BoxLayout
from kivy.uix.textinput import TextInput
from kivy.uix.button import Button
from kivy.uix.label import Label
from kivy.core.window import Window

# استيراد محرك OverCaul الذي أنشأناه
from overcaul_engine import OverCaulPro

# ضبط لون الخلفية للوضع الليلي
Window.clearcolor = (0.1, 0.1, 0.12, 1)


class OverCaulIDE(BoxLayout):
    def __init__(self, **kwargs):
        super().__init__(orientation="vertical", padding=15, spacing=10, **kwargs)
        self.engine = OverCaulPro()

        # شريط العنوان
        header = Label(
            text="OverCaul Studio v11.0",
            size_hint=(1, 0.08),
            font_size="20sp",
            bold=True,
            color=(0.2, 0.8, 0.6, 1)
        )
        self.add_widget(header)

        # محرر الكود
        self.code_input = TextInput(
            text='x = 15\ny = 25\nprint "المجموع هو:"\nprint x + y',
            size_hint=(1, 0.5),
            font_size="16sp",
            background_color=(0.15, 0.15, 0.18, 1),
            foreground_color=(1, 1, 1, 1),
            cursor_color=(0.2, 0.8, 0.6, 1)
        )
        self.add_widget(self.code_input)

        # أزرار التحكم (تشغيل / مسح)
        btn_bar = BoxLayout(size_hint=(1, 0.1), spacing=10)

        run_btn = Button(
            text="▶ تشغيل (Run)",
            background_color=(0.15, 0.65, 0.45, 1),
            font_size="18sp",
            bold=True
        )
        run_btn.bind(on_press=self.run_code)

        clear_btn = Button(
            text="🗑 مسح",
            background_color=(0.7, 0.25, 0.25, 1),
            font_size="18sp"
        )
        clear_btn.bind(on_press=self.clear_output)

        btn_bar.add_widget(run_btn)
        btn_bar.add_widget(clear_btn)
        self.add_widget(btn_bar)

        # شاشة المخرجات (Console)
        self.output_box = TextInput(
            text="جاهز للتشغيل...",
            readonly=True,
            size_hint=(1, 0.32),
            font_size="15sp",
            background_color=(0.07, 0.07, 0.09, 1),
            foreground_color=(0.4, 0.95, 0.5, 1)
        )
        self.add_widget(self.output_box)

    def run_code(self, instance):
        code = self.code_input.text
        buf = io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                self.engine.execute(code)
            result = buf.getvalue().strip()
            self.output_box.text = result if result else "(تم التنفيذ بنجاح بدون مخرجات)"
        except Exception as e:
            self.output_box.text = f"[خطأ]: {e}"

    def clear_output(self, instance):
        self.output_box.text = ""


class OverCaulApp(App):
    def build(self):
        return OverCaulIDE()


if __name__ == "__main__":
    OverCaulApp().run()
