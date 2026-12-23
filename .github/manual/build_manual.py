#!/usr/bin/env python3
import os
import re
import sys
from pathlib import Path
import markdown
from pygments.formatters import HtmlFormatter
from weasyprint import HTML

WIKI_DIR = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("wiki-temp")
OUTPUT_PDF = Path(sys.argv[2]) if len(sys.argv) > 2 else Path("MOCKA-User-Manual.pdf")
TEMPLATE_PATH = Path(__file__).parent / "cover_colophon.html"

def slug_to_id(slug: str) -> str:
    return re.sub(r"[^a-zA-Z0-9_-]+", "-", slug).strip("-").lower()

def get_ordered_wiki_files(wiki_dir: Path) -> list[Path]:
    home_file = None
    for f in wiki_dir.glob("*.md"):
        if f.name.lower() == "home.md":
            home_file = f
            break

    ordered_files = []
    seen_names = set()

    if home_file and home_file.exists():
        ordered_files.append(home_file)
        seen_names.add(home_file.name.lower())

        home_text = home_file.read_text(encoding="utf-8")
        links = re.findall(r"\[[^\]]+\]\(([^)#\s]+)(?:#[^)]+)?\)", home_text)
        disk_files = {f.name.lower(): f for f in wiki_dir.glob("*.md") if not f.name.startswith("_")}

        for raw_target in links:
            if raw_target.startswith(("http://", "https://", "mailto:")):
                continue
            slug = raw_target.removesuffix(".md")
            candidate = f"{slug}.md".lower()
            if candidate in disk_files and candidate not in seen_names:
                ordered_files.append(disk_files[candidate])
                seen_names.add(candidate)

    for f in sorted(wiki_dir.glob("*.md"), key=lambda p: p.name.lower()):
        if not f.name.startswith("_") and f.name.lower() not in seen_names:
            ordered_files.append(f)
            seen_names.add(f.name.lower())

    return ordered_files

def clean_toc_page(md_text: str) -> str:
    # Replace Wiki top banner with a clean Table of Contents heading
    md_text = re.sub(
        r"(?is)^\s*#\s*MOCKA User Manual.*?##\s*Online Version\s*",
        "# Table of Contents\n\n",
        md_text,
    )
    # Strip trailing horizontal rule and PDF Version section at the bottom
    md_text = re.sub(
        r"(?is)\n---\s*\n+##\s*PDF Version[\s\S]*$",
        "",
        md_text,
    )
    return md_text

def normalize_markdown(text: str) -> str:
    text = text.replace("\(\(\r\)\\)n", "\n").replace("\(\r\)", "\n").replace("\u00a0", " ")

    parts = re.split(r"(```[\s\S]*?```)", text)
    for i in range(0, len(parts), 2):
        chunk = parts[i]

        # 1. Strip wiki bottom navigation lines containing Table of Contents
        lines = chunk.splitlines()
        cleaned_lines = [
            line for line in lines
            if not ("Table of Contents" in line and ("|" in line or "«" in line or "&laquo;" in line))
        ]
        chunk = "\n".join(cleaned_lines)

        # 2. Ensure blank line before bullet lists following a paragraph
        chunk = re.sub(r"([^\n])\n([ \t]*[\*\-\+][ \t]+)", r"\1\n\n\2", chunk)

        # 3. Clean raw inline LaTeX ... expressions
        def repl_math(m):
            expr = m.group(1)
            expr = expr.replace(r"θ", "0").replace(r"\#", "#").replace(r"\$", "\$")
            expr = expr.replace(r"\_", "_").replace(r"\*", "*").replace(r"\^", "^")
            return expr

        chunk = re.sub(r"\$([^\$\n]+?)\$", repl_math, chunk)
        parts[i] = chunk

    return "".join(parts)

def resolve_wiki_links(md_text: str) -> str:
    def convert_wikilink(match):
        inner = match.group(1).strip()
        if "|" in inner:
            label, target = [part.strip() for part in inner.split("|", 1)]
        else:
            label, target = inner, inner.replace(" ", "-")
        return f"[{label}]({target})"

    md_text = re.sub(r"\[\[([^\]]+)\]\]", convert_wikilink, md_text)

    def rewrite_link(match):
        label, target = match.group(1), match.group(2).strip()
        if target.startswith(("http://", "https://", "mailto:")):
            return match.group(0)
        if target.startswith("#"):
            return f"[{label}](#{slug_to_id(target[1:])})"

        parts = target.split("#", 1)
        page_slug = parts[0].removesuffix(".md")
        anchor = slug_to_id(parts[1]) if len(parts) > 1 and parts[1] else slug_to_id(page_slug)
        return f"[{label}](#{anchor})"

    return re.sub(r"\[([^\]]+)\]\(([^)]+)\)", rewrite_link, md_text)

def main():
    pygments_css = HtmlFormatter(style="bw").get_style_defs(".codehilite")

    md = markdown.Markdown(
        extensions=["codehilite", "fenced_code", "tables", "toc"],
        extension_configs={"codehilite": {"guess_lang": False}},
    )

    chapters_html = []
    ordered_files = get_ordered_wiki_files(WIKI_DIR)

    for filepath in ordered_files:
        md_text = filepath.read_text(encoding="utf-8")
        if filepath.name.lower() == "home.md":
            md_text = clean_toc_page(md_text)

        # Normalize ```modula-2 code fences to ```modula2 for Pygments
        md_text = re.sub(r"(?im)^([ \t]*```)[ \t]*modula-2\b", r"\1modula2", md_text)

        # Normalize lists, nav bars, and inline math
        md_text = normalize_markdown(md_text)

        # Resolve cross-page links to internal PDF #anchors
        md_text = resolve_wiki_links(md_text)

        md.reset()
        body = md.convert(md_text)
        section_id = slug_to_id(filepath.stem)
        chapters_html.append(f'<section class="chapter" id="{section_id}">{body}</section>')

    body_css = f"""
    <style>
      @page content {{
        size: A4 portrait;
        margin: 24mm 22mm 22mm 22mm;
        @top-left {{
          content: "MOCKA Modula-2 Compiler System — User Manual";
          font-family: "Helvetica Neue", Helvetica, "Liberation Sans", Arial, sans-serif;
          font-size: 8pt;
          color: #444444;
          border-bottom: 0.75pt solid #888888;
          padding-bottom: 1.5mm;
          margin-bottom: 6mm;
          vertical-align: bottom;
          width: 75%;
          text-align: left;
        }}
        @top-right {{
          content: "Release 2612";
          font-family: "Helvetica Neue", Helvetica, "Liberation Sans", Arial, sans-serif;
          font-size: 8pt;
          color: #444444;
          border-bottom: 0.75pt solid #888888;
          padding-bottom: 1.5mm;
          margin-bottom: 6mm;
          vertical-align: bottom;
          width: 25%;
          text-align: right;
        }}
        @bottom-left {{
          content: "MOCKA DOCUMENTATION SERIES";
          font-family: "Helvetica Neue", Helvetica, "Liberation Sans", Arial, sans-serif;
          font-size: 7.5pt;
          color: #555555;
          border-top: 0.75pt solid #888888;
          padding-top: 1.5mm;
          margin-top: 6mm;
          vertical-align: top;
          width: 75%;
          text-align: left;
        }}
        @bottom-right {{
          content: "Page " counter(page);
          font-family: "Helvetica Neue", Helvetica, "Liberation Sans", Arial, sans-serif;
          font-size: 8pt;
          color: #444444;
          border-top: 0.75pt solid #888888;
          padding-top: 1.5mm;
          margin-top: 6mm;
          vertical-align: top;
          width: 25%;
          text-align: right;
        }}
      }}

      .wiki-body {{
        page: content;
        page-break-before: always;
        break-before: page;
        font-size: 9.8pt;
        line-height: 1.52;
      }}

      .chapter {{
        page-break-before: always;
        break-before: page;
      }}

      .chapter:first-child {{
        page-break-before: auto;
        break-before: auto;
      }}

      .wiki-body h1 {{
        font-size: 18pt;
        font-weight: 700;
        border-bottom: 1.5pt solid #000000;
        padding-bottom: 2mm;
        margin-top: 0;
        margin-bottom: 4mm;
        page-break-after: avoid;
        break-after: avoid;
      }}

      .wiki-body h2 {{
        font-size: 13pt;
        font-weight: 700;
        margin-top: 6mm;
        margin-bottom: 3mm;
        page-break-after: avoid;
        break-after: avoid;
      }}

      .wiki-body h3 {{
        font-size: 11pt;
        font-weight: 700;
        margin-top: 4.5mm;
        margin-bottom: 2mm;
        page-break-after: avoid;
        break-after: avoid;
      }}

      .wiki-body p {{
        margin-bottom: 3mm;
      }}

      .wiki-body ul, .wiki-body ol {{
        margin-left: 6mm;
        margin-bottom: 3mm;
      }}

      .wiki-body li {{
        margin-bottom: 1.2mm;
      }}

      .wiki-body pre, .codehilite pre {{
        font-family: "Liberation Mono", "DejaVu Sans Mono", Menlo, Monaco, Consolas, monospace;
        font-size: 8.5pt;
        line-height: 1.4;
        background-color: #f7f7f7;
        border-left: 2pt solid #000000;
        padding: 3mm 4mm;
        margin: 3mm 0 4mm 0;
        white-space: pre-wrap;
        word-wrap: break-word;
      }}

      .wiki-body code {{
        font-family: "Liberation Mono", "DejaVu Sans Mono", Menlo, Monaco, Consolas, monospace;
        font-size: 8.8pt;
      }}

      .wiki-body table {{
        width: 100%;
        border-collapse: collapse;
        margin: 3mm 0 4mm 0;
      }}

      .wiki-body th {{
        font-size: 8.5pt;
        font-weight: 700;
        text-align: left;
        border-top: 1pt solid #000000;
        border-bottom: 1pt solid #000000;
        padding: 1.8mm 2mm;
      }}

      .wiki-body td {{
        font-size: 8.8pt;
        border-bottom: 0.5pt solid #888888;
        padding: 1.8mm 2mm;
        vertical-align: top;
      }}

      .wiki-body a {{
        color: #000000;
        text-decoration: none;
      }}

      {pygments_css}
    </style>
    """

    template_html = TEMPLATE_PATH.read_text(encoding="utf-8")
    combined_html = template_html.replace("</head>", f"{body_css}\n</head>")
    combined_html = combined_html.replace(
        "</body>",
        f'<div class="wiki-body">\n{"".join(chapters_html)}\n</div>\n</body>',
    )

    HTML(string=combined_html, base_url=str(WIKI_DIR.resolve())).write_pdf(str(OUTPUT_PDF))
    print(f"Built {OUTPUT_PDF} from {len(chapters_html)} wiki pages.")

if __name__ == "__main__":
    main()


