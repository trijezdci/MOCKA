import glob
import os
import re
import markdown
from pygments.formatters import HtmlFormatter
from weasyprint import HTML

pygments_css = HtmlFormatter(style="default").get_style_defs(".codehilite")

def sort_key(filepath):
    name = os.path.basename(filepath).lower()
    if name == "home.md":
        return (0, name)
    if "appendix" in name:
        return (2, name)
    if "reference" in name:
        return (3, name)
    return (1, name)

chapters_html = []
for filepath in sorted(glob.glob("wiki-temp/*.md"), key=sort_key):
    filename = os.path.basename(filepath)
    if filename.startswith("_"):
        continue
    with open(filepath, "r", encoding="utf-8") as f:
        md_text = f.read()
    md_text = re.sub(r"(?im)^([ \t]*```)[ \t]*modula-2\b", r"\1modula2", md_text)
    body = markdown.markdown(
        md_text,
        extensions=['codehilite', 'fenced_code', 'tables'],
        extension_configs={'codehilite': {'guess_lang': False}}
    )
    chapters_html.append(f'<section class="chapter">{body}</section>')

full_html = f"""<!DOCTYPE html>
<html>
<head>
<meta charset="utf-8">
<style>
  @page {{
    size: A4;
    margin: 22mm 20mm 22mm 20mm;
    @top-right {{
      content: "MOCKA User Manual (2026)";
      font-family: "Liberation Sans", "DejaVu Sans", sans-serif;
      font-size: 8.5pt;
      color: #666;
    }}
    @bottom-center {{
      content: "Page " counter(page) " of " counter(pages);
      font-family: "Liberation Sans", "DejaVu Sans", sans-serif;
      font-size: 8.5pt;
      color: #555;
    }}
  }}
  @page :first {{
    @top-right {{ content: none; }}
  }}
  body {{
    font-family: "Liberation Sans", "DejaVu Sans", Helvetica, Arial, sans-serif;
    font-size: 10pt;
    line-height: 1.6;
    color: #1f2328;
  }}
  h1, h2, h3, h4 {{
    font-family: "Liberation Sans", "DejaVu Sans", Helvetica, Arial, sans-serif;
    color: #111;
    page-break-after: avoid;
  }}
  h1 {{ border-bottom: 1px solid #d0d7de; padding-bottom: 4px; }}
  h2 {{ border-bottom: 1px solid #eaeef2; padding-bottom: 3px; }}
  a {{
    color: #5c3a21;
    text-decoration: none;
  }}
  .chapter {{ page-break-before: always; }}
  .chapter:first-child {{ page-break-before: auto; }}
  pre {{
    background: #f6f8fa;
    padding: 8px 10px;
    border: 1px solid #d0d7de;
    border-radius: 4px;
    font-family: "DejaVu Sans Mono", "Liberation Mono", monospace;
    font-size: 8.5pt;
    line-height: 1.45;
    white-space: pre-wrap;
    word-wrap: break-word;
  }}
  code {{
    font-family: "DejaVu Sans Mono", "Liberation Mono", monospace;
    font-size: 9pt;
  }}
  table {{
    border-collapse: collapse;
    width: 100%;
    font-size: 9.5pt;
    margin: 12px 0;
  }}
  th, td {{
    border: 1px solid #d0d7de;
    padding: 6px 8px;
    text-align: left;
  }}
  th {{
    background: #f6f8fa;
  }}
  {pygments_css}
</style>
</head>
<body>
{''.join(chapters_html)}
</body>
</html>"""

HTML(string=full_html).write_pdf("MOCKA-User-Manual.pdf")
