"""Rebuild motion.gif beside this script with Python 3 and Pillow.

    python -m pip install Pillow
    python make_motion.py

The cube describes one fixed partition. It does not optimize the partition
or use the asymptotic formula to estimate a finite graph's chromatic number.
"""

from itertools import combinations, product
from math import cos, pi, sin
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


WIDTH, HEIGHT, SCALE = 840, 430, 3
INK = (11, 25, 43)
PAPER = (248, 243, 229)
SLATE = (167, 193, 214)
GRID = (73, 110, 142)
LINE = (45, 70, 96)
MINT = (69, 224, 196)
HONEY = (255, 195, 91)
CORAL = (255, 123, 108)

# A cyclic Gray code changes the rule for exactly one group at a time.
ROUTE = [tuple(map(int, f"{i ^ (i >> 1):03b}")) for i in range(8)]
HOLD, MOVE = 6, 11


def check_patterns():
    # Edges between groups never affect validity. Exhaust the other nine
    # independent coin flips, three per group, without assuming the count.
    accepted = []
    ordinary = []
    for edges in product((0, 1), repeat=9):
        counts = [sum(edges[j:j + 3]) for j in (0, 3, 6)]
        if all(count == 0 for count in counts):
            ordinary.append(edges)
        if all(count in (0, 3) for count in counts):
            accepted.append(tuple(count // 3 for count in counts))
    assert 2 ** 9 == 512 and ordinary == [(0,) * 9]
    assert len(accepted) == 8 and sorted(accepted) == sorted(ROUTE)
    for a, b in zip(ROUTE, ROUTE[1:] + ROUTE[:1]):
        assert sum(u != v for u, v in zip(a, b)) == 1


def font(size, style="regular"):
    family, backup = {
        "regular": ("segoeui", "DejaVuSans"),
        "bold": ("segoeuib", "DejaVuSans-Bold"),
        "mono": ("consolab", "DejaVuSansMono-Bold"),
    }[style]
    for path in (f"C:/Windows/Fonts/{family}.ttf", f"{backup}.ttf"):
        try:
            return ImageFont.truetype(path, size * SCALE)
        except OSError:
            continue
    return ImageFont.load_default(size=size * SCALE)


HEADER = font(24, "bold")
BIT = font(38, "mono")
CODE = font(20, "mono")
STATUS = font(18)
FOOT = font(20, "bold")
RATIO = font(25, "mono")


def mix(a, b, t):
    return tuple(x + (y - x) * t for x, y in zip(a, b))


def shade(a, b, t):
    return tuple(round(value) for value in mix(a, b, t))


def xy(point):
    return tuple(round(value * SCALE) for value in point)


def label(draw, point, string, face, color=PAPER, anchor="mm"):
    draw.text(xy(point), string, color, face, anchor=anchor)


def disk(draw, point, radius, color):
    x, y = point
    draw.ellipse([xy((x - radius, y - radius)), xy((x + radius, y + radius))], color)


def stroke(draw, a, b, color, width=1):
    draw.line([xy(a), xy(b)], color, round(width * SCALE))


def group(draw, x, before, after, phase):
    # Fade the three internal edges together. The two endpoints of the
    # transition represent the two possible homogeneous graphs on a triple.
    fullness = before + (after - before) * phase
    pulse = sin(pi * phase) if before != after else 0
    group_color = shade(MINT, HONEY, fullness)
    center = (x, 204)
    fill = shade(INK, group_color, 0.095)
    disk(draw, center, 56 + pulse * 5, shade(INK, group_color, 0.46 + pulse * 0.5))
    disk(draw, center, 54 + pulse * 5, fill)
    vertices = [(x + (36 + pulse * 3) * cos(theta),
                 204 + (36 + pulse * 3) * sin(theta))
                for theta in (-pi / 2, pi / 6, 5 * pi / 6)]
    for p, q in combinations(vertices, 2):
        stroke(draw, p, q, shade(fill, HONEY, fullness), 4.5)
    for p in vertices:
        disk(draw, p, 11.5, INK)
        disk(draw, p, 8.5, group_color)
    bit = int(fullness >= 0.5)
    # Hide the binary label while its class changes between the two states.
    visibility = max(0, 1 - pulse * 1.1)
    label(draw, (x, 112), str(bit), BIT, shade(INK, group_color, visibility))
    label(draw, (x, 288), "All edges" if bit else "No edges", STATUS,
          shade(INK, PAPER, visibility))


def corner(bits):
    a, b, c = bits
    return 514 + a * 174 + c * 71, 159 + b * 140 - c * 61


def cube(draw, start, end, phase):
    # A cube edge joins those two words that differ in just one coordinate.
    for a, b in combinations(ROUTE, 2):
        if sum(u != v for u, v in zip(a, b)) == 1:
            stroke(draw, corner(a), corner(b), GRID, 2.2)
    origin, target = corner(start), corner(end)
    head = mix(origin, target, phase)
    stroke(draw, origin, head, CORAL, 4)
    for bits in ROUTE:
        focus = (1 - phase if bits == start else phase if bits == end else 0)
        point = corner(bits)
        x, y = point
        outward = 1 if bits[0] else -1
        ink = MINT if not any(bits) else SLATE
        disk(draw, point, 10, INK)
        disk(draw, point, 6, ink)
        code = "".join(str(bit) for bit in bits)
        label(draw, (x + 36 * outward, y), code, CODE, shade(ink, PAPER, focus))
    disk(draw, head, 17, shade(INK, CORAL, 0.27))
    disk(draw, head, 11.5, CORAL)
    disk(draw, head, 6, INK)
    disk(draw, head, 3, PAPER)


def render(index, phase):
    start, end = ROUTE[index], ROUTE[(index + 1) % len(ROUTE)]
    image = Image.new("RGB", (WIDTH * SCALE, HEIGHT * SCALE), INK)
    draw = ImageDraw.Draw(image)
    label(draw, (215, 31), "Three groups of three", HEADER)
    label(draw, (637, 31), "Eight valid patterns", HEADER)
    stroke(draw, (29, 64), (811, 64), LINE)
    stroke(draw, (434, 84), (434, 321), LINE)
    for x, u, v in zip((86, 217, 348), start, end):
        group(draw, x, u, v, phase)
    cube(draw, start, end, phase)
    stroke(draw, (29, 347), (811, 347), LINE)
    label(draw, (187, 386), "Coloring", FOOT, anchor="rm")
    label(draw, (211, 388), "1 / 512", RATIO, MINT, anchor="lm")
    label(draw, (612, 386), "Cocoloring", FOOT, anchor="rm")
    label(draw, (636, 388), "8 / 512", RATIO, CORAL, anchor="lm")
    return image.resize((WIDTH, HEIGHT), Image.Resampling.LANCZOS)


def main():
    check_patterns()
    # Reuse one color table to avoid flicker in the lettering and cube.
    palette = Image.new("P", (1, 1))
    swatches = [INK] + [shade(INK, color, t / 30)
                        for color in (PAPER, MINT, HONEY, CORAL, SLATE, LINE, GRID)
                        for t in range(1, 31)]
    swatches += [shade(MINT, HONEY, i / 30) for i in range(31)]
    palette.putpalette(bytes(x for rgb in swatches for x in rgb))
    frames, durations = [], []
    for i in range(len(ROUTE)):
        for step in range(MOVE):
            t = step / MOVE
            image = render(i, t * t * (3 - 2 * t))
            frames.append(image.quantize(palette=palette, dither=Image.Dither.NONE))
            durations.append(70 * (HOLD if step == 0 else 1))
    frames[0].save(Path(__file__).with_name("motion.gif"), save_all=True,
                   append_images=frames[1:], duration=durations, loop=0,
                   disposal=1, optimize=False)


if __name__ == "__main__":
    main()
