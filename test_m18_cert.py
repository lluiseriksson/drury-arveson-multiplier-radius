import ast
import pathlib
import verify_m18_zero_float as v


FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_zero_float(path):
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_lits = 0
    bad_calls = 0
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                bad_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports.append(node.module)
    return (float_lits, bad_calls, bad_imports)


def test_ast_zero_float():
    res = audit_zero_float(v.__file__)
    assert res == (0, 0, []), f"AST_AUDIT failed: {res}"


def test_theorem1_platonic():
    r = v.verify_theorem1_gradient_ball_and_platonic()
    assert r == {"W_sq": "9/4", "Tet_sq": "3", "Oct_sq": "9/2"}


def test_theorem2_3_da_bounds():
    r = v.verify_theorem2_and_3_da_bounds()
    assert r["DA2_enhanced_rt_gt_0564"]
    assert r["DA2_upper_lt_0841"]
    assert r["Enhanced_RT_certified_10_dims"] == [2, 3, 4, 5, 6, 8, 10, 20, 50, 100]


def test_theorem4_complete_pick():
    r = v.verify_theorem4_complete_pick_p_bohr()
    assert r["p_threshold_cases"] == 20
    assert r["p3_phase_transition_verified"]
