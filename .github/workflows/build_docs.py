import glob
import os
import re
import markdown
from pygments.formatters import HtmlFormatter

CODEBERG_USER = "trijezdci"
BASE_URL = f"https://{CODEBERG_USER}.codeberg.page/MOCKA"

os.makedirs("site_out", exist_ok=True)
links = []
sitemap_urls = []
pygments_css = HtmlFormatter(style="default").get_style_defs(".codehilite")

def fix_links(md_text):
    # 1. Convert [[Page Name]] or [[Label|Page Name]] to [Label](Page-Name.html)
    def repl_wiki(m):
        parts = m.group(1).split("|")
        label = parts[0].strip()
        target = parts[-1].strip().replace(" ", "-")
        out = "index.html" if target.lower() == "home" else f"{target}.html"
        return f"[{label}]({out})"
    md_text = re.sub(r"\[\[([^\]]+)\]\]", repl_wiki, md_text)

    # 2. Convert [Text](target) including /trijezdci/MOCKA/wiki/... and full GitHub Wiki URLs
    def repl_md(m):
        label, url = m.group(1), m.group(2).strip()
        prefixes = (
            f"https://github.com{CODEBERG_USER}/MOCKA/wiki/",
            f"/{CODEBERG_USER}/MOCKA/wiki/",
        )
        matched_prefix = False
        for p in prefixes:
            if url.startswith(p):
                url = url[len(p):]
                matched_prefix = True
                break
        if not matched_prefix:
            if url in (f"https://github.com{CODEBERG_USER}/MOCKA/wiki", f"/{CODEBERG_USER}/MOCKA/wiki"):
                url = "Home"
            elif url.startswith(("http://", "https://", "#", "mailto:")):
                return m.group(0)

        anchor = ""
        if "#" in url:
            url, anchor = url.split("#", 1)
            anchor = "#" + anchor
        if url.endswith(".md"):
            url = url[:-3]
        if not url.endswith(".html") and url != "":
            url = "index.html" if url.lower() == "home" else f"{url}.html"
        return f"[{label}]({url}{anchor})"

    return re.sub(r"\[([^\]]+)\]\(([^)]+)\)", repl_md, md_text)

for filepath in sorted(glob.glob("wiki-temp/*.md")):
    filename = os.path.basename(filepath)
    if filename.startswith("_"):
        continue
    name_no_ext = os.path.splitext(filename)[0]
    
    with open(filepath, "r", encoding="utf-8") as f:
        md_text = re.sub(r"(?im)^([ \t]*```)[ \t]*modula-2\b", r"\1modula2", fix_links(f.read()))
        
    html_body = markdown.markdown(
        md_text,
        extensions=['fenced_code', 'tables', 'codehilite'],
        extension_configs={'codehilite': {'guess_lang': False}}
    )
    
    full_html = f"""<!DOCTYPE html>
<html>
<head>
<meta charset="utf-8">
<title>{name_no_ext.replace("-", " ")} - MOCKA</title>
<style>
  body {{ font-family: sans-serif; line-height: 1.6; max-width: 820px; margin: 40px auto; padding: 0 20px; color: #111; }}
  pre {{ background: #f8f8f8; padding: 12px; overflow-x: auto; border: 1px solid #ccc; }}
  code {{ font-family: monospace; }}
  table {{ border-collapse: collapse; width: 100%; }}
  th, td {{ border: 1px solid #ccc; padding: 8px; text-align: left; }}
  {pygments_css}
</style>
</head>
<body>
<p><a href="index.html">&larr; MOCKA Manual Index</a></p>
<hr>
{html_body}
</body>
</html>"""

    out_name = "index.html" if name_no_ext.lower() == "home" else f"{name_no_ext}.html"
    with open(f"site_out/{out_name}", "w", encoding="utf-8") as f:
        f.write(full_html)
        
    sitemap_urls.append(f"<url><loc>{BASE_URL}/{out_name}</loc></url>")
    if out_name != "index.html":
        links.append(f'<li><a href="{out_name}">{name_no_ext.replace("-", " ")}</a></li>')

if not os.path.exists("site_out/index.html"):
    index_html = f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>MOCKA Manual</title></head>
<body style="font-family: sans-serif; max-width: 820px; margin: 40px auto;">
<h1>MOCKA Documentation</h1><ul>{''.join(links)}</ul>
</body></html>"""
    with open("site_out/index.html", "w", encoding="utf-8") as f:
        f.write(index_html)

with open("site_out/sitemap.xml", "w", encoding="utf-8") as f:
    f.write('<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://sitemaps.org">\n')
    f.write("\n".join(sitemap_urls))
    f.write("\n</urlset>")
