"""Exact algebra checks for the strengthened homoclinic proof draft.

Run with Python 3 and SymPy. These checks verify identities, not the
topological or cited dynamical-systems theorems in the manuscript.
"""
import json
from pathlib import Path
import sympy as s

checks = []


def check(name, expression):
    residual = s.factor(s.simplify(expression))
    assert residual == 0, (name, residual)
    checks.append({"check": name, "residual": str(residual), "passed": True})


x, y, a, b, A = s.symbols("x y alpha beta A", positive=True)
D, R = b - a, b - 1
F = s.Matrix([A * (x - a*y) * (x - b*y), y * (x-y-1)])
J = F.jacobian([x, y])
E = {x: b/R, y: 1/R}
S = {x: a/(a-1), y: 1/(a-1)}
for label, point in [("E", E), ("S", S)]:
    for i in range(2):
        check(f"equilibrium_{label}_{i}", F[i].subs(point))
check("trace_E", s.trace(J.subs(E)) - (A*D-1)/R)
check("det_E", J.subs(E).det() - A*D/R)
check("trace_S", s.trace(J.subs(S)) + (A*D+1)/(a-1))
check("det_S", J.subs(S).det() + A*D/(a-1))
check("y_extremum", F[0].subs(x, 1+y)
      - A*(1-(a-1)*y)*(1-(b-1)*y))
h = s.symbols("h", positive=True)
disc = (h-1)**2 - 4*h*R
h_node = (s.sqrt(b)+s.sqrt(b-1))**2
check("node_threshold", disc.subs(h, h_node))

u, v = s.symbols("u v", real=True)
omega = 1/s.sqrt(R)
shift = {x: b/R+u-s.sqrt(R)*v, y: 1/R+u}
uh = s.expand(F[1].subs(shift).subs(A, 1/D))
vh = s.expand(-(F[0]-F[1]).subs(shift).subs(A, 1/D)/s.sqrt(R))
P = s.simplify(uh+omega*v)
Q = s.simplify(vh-omega*u)
check("Hopf_P", P+s.sqrt(R)*u*v)
check("Hopf_Q", Q+s.sqrt(R)/D*((a-1)*u**2+2*s.sqrt(R)*u*v+v**2))


def derivative(polynomial, i, j):
    return s.simplify(s.diff(polynomial, u, i, v, j).subs({u: 0, v: 0}))


l1 = (derivative(P, 1, 1)*(derivative(P, 2, 0)+derivative(P, 0, 2))
      - derivative(Q, 1, 1)*(derivative(Q, 2, 0)+derivative(Q, 0, 2))
      - derivative(P, 2, 0)*derivative(Q, 2, 0)
      + derivative(P, 0, 2)*derivative(Q, 0, 2))/(16*omega)
check("Hopf_l1", l1+a*R**2/(4*D**2))

r, c, k, q = s.symbols("r c s q", positive=True)
X, Y = s.symbols("X Y", positive=True)
K1, K2, K3, K4 = s.symbols("k1 k2 k3 k4", positive=True)
physical = s.Matrix([K1*x**2-K2*x*y+c*K4*y**2,
                     r*K2*x*y-K3*y-k*K4*y**2])
scaling = {x: K3*X/(r*K2), y: K3*Y/(k*K4)}
normalized = s.Matrix([r*K2*physical[0]/K3**2,
                       k*K4*physical[1]/K3**2]).subs(scaling)
check("mass_action_normalization_X", normalized[0]
      - (K1/(r*K2)*X**2-K2/(k*K4)*X*Y+r*c*K2/(k**2*K4)*Y**2))
check("mass_action_normalization_Y", normalized[1]-Y*(X-Y-1))
check("fixed_ratio_factorization_h",
      (2*h/(3*q)*X**2-3*h*X*Y+3*q*h*Y**2)
      - 2*h/(3*q)*(X-3*q*Y/2)*(X-3*q*Y))

eps, eta = s.symbols("epsilon eta", positive=True)
d = 2*q-1
y0 = 1/d
B = eta/eps
aa = eta*(1-eps**2)/(4*q*eps)
YY = y0+eps*v
XX = 2*q*YY+eps*u
fx = s.expand(aa*XX**2-B*XX*YY+q*B*YY**2)
gy = s.expand(YY*(XX-YY-1))
V = YY*(u+d*v)
U = eta/(4*q)*(u**2-(2*q*YY+eps*u)**2)-2*q*V
check("exact_blowup_v", gy-eps*V)
check("exact_blowup_u", fx-eps*(U+2*q*V))
U0 = eta/(4*q)*(u**2-4*q**2*y0**2)-2*q*(y0*u+v)
V0 = y0*u+v
check("blowup_limit_u", U.subs(eps, 0)-U0)
check("blowup_limit_v", V.subs(eps, 0)-V0)
z = -eta*u/q
w = 2*eta*U0/q
G = s.Matrix([z, w])
check("BT_map_Jacobian", G.jacobian([u, v]).det()-4*eta**2/q)
bt = -2*G.jacobian([u, v])*s.Matrix([U0, V0])
m = 2*eta*y0
b0 = 2*y0
check("BT_first_equation", bt[0]-w)
check("BT_second_equation", bt[1]-(z**2-m**2+(b0+z)*w))
ae, be = 2*q/(1+eps), 2*q/(1-eps)
check("singular_factor_gap", aa*(be-ae)-eta)

networks = [(2, 2, 0), (2, 3, 0), (2, 2, 1), (3, 1, 0),
            (3, 2, 0), (3, 3, 0), (3, 2, 1)]
expected = [1, s.Rational(3, 2), 2, 1, 2, 3, 4]
for i, ((bb, cc, dd), qq) in enumerate(zip(networks, expected), 1):
    check(f"network_{i}_q", s.Rational((bb-1)*cc, 2-dd)-qq)


# Strengthened proof: a parameter-independent Dulac multiplier.
p_dulac=-2*b/(b-a)
divF=s.trace(J)
div_dulac_over_D=divF+p_dulac*F[0]/x-F[1]/y
dulac_target=-(2*A*a/(b-a))*(x-b*y)**2/x+(A*(b-a)-1)*y
check("strengthened_Dulac_identity", div_dulac_over_D-dulac_target)

# The exact cohomological identity for the A-Melnikov integral.
psi=F[1]**2/(2*y)
Lpsi=s.diff(psi,x)*F[0]+s.diff(psi,y)*F[1]-divF*psi
melnikov_target=F[0]*F[1]-(A*x/y+(1-A*(a+b))/2)*F[1]**2
check("A_Melnikov_integration_by_parts", Lpsi-melnikov_target)

# BT weighted derivatives: (W phi)'/W = L_F phi - div(F) phi.
zz,ww,mm,gamma=s.symbols("z_bt w_bt m_bt gamma_bt", real=True)
FB=s.Matrix([ww,zz**2-mm**2+(gamma+zz)*ww])
divB=gamma+zz
check("BT_weighted_velocity", FB[1]-divB*ww-(zz**2-mm**2))
check("BT_weighted_displacement", FB[0]-divB*(zz-mm)
      -(ww-(gamma+zz)*(zz-mm)))
check("BT_weighted_factor_decomposition",
      (gamma+zz)*(zz-mm)-(gamma-mm)*(zz-mm)-(zz**2-mm**2))
check("BT_m_Melnikov_determinant", FB.row_join(FB.diff(mm)).det()+2*mm*ww)
check("BT_gamma_Melnikov_determinant", FB.row_join(FB.diff(gamma)).det()-ww**2)

# All two-equilibrium parameter values are covered by (epsilon,h).
check("epsilon_discriminant_coordinate", 1-4*q*aa/B-eps**2)
check("h_discriminant_coordinate", B**2-4*q*aa*B-eta**2)
check("alpha_beta_fixed_q", ae*be/(ae+be)-q)
check("epsilon_factorization", aa*(X-ae*Y)*(X-be*Y)
      -(aa*X**2-B*X*Y+q*B*Y**2))

# Uniform scaled compactness uses these exact extrema identities.
ys=(1+eps)/(d-eps)
ye=(1-eps)/(d+eps)
check("scaled_saddle_y", ys-1/(ae-1))
check("scaled_focus_y", ye-1/(be-1))
check("scaled_v_upper", (ys-y0)/eps-2*q/(d*(d-eps)))
check("scaled_u_saddle", (ae*ys-2*q*ys)/eps+2*q/(d-eps))
check("scaled_u_focus", (be*ye-2*q*ye)/eps-2*q/(d+eps))
check("scaled_linear_coordinate_velocity", U+2*q*V-eta/(4*q)*(u**2-XX**2))
check("scaled_u_extremum_equation",
      (4*q/eta)*U-(u**2-XX**2-(8*q**2/eta)*YY*(u+d*v)))
check("scaled_section_X", XX.subs(v,-u/d)-(2*q/d-eps*u/d))
check("scaled_section_crossing", (U+d*V).subs(v,-u/d)
      -eta/(4*q)*(u**2-XX.subs(v,-u/d)**2))

# General physical rates, without fixing k2 or k3.
q_network=r*c/k
rate1=r*K2*eta*(1-eps**2)/(4*q_network*eps)
rate4=K2*eps/(k*eta)
check("physical_epsilon_coordinate", 1-4*c*rate1*rate4/K2**2-eps**2)
check("physical_h_coordinate", K2**2-4*c*rate1*rate4
      -(k*rate4*eta)**2)
check("physical_a_parameter", rate1/(r*K2)
      -eta*(1-eps**2)/(4*q_network*eps))
check("physical_B_parameter", K2/(k*rate4)-eta/eps)

result = {
    "scope": "Exact symbolic identities; not a formalization of the analytic proofs.",
    "sympy_version": s.__version__,
    "passed": len(checks),
    "failed": 0,
    "checks": checks,
}
path = Path(__file__).with_name("strengthened_symbolic_verification.json")
path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
print(json.dumps({"passed": len(checks), "failed": 0, "report": str(path)}))
