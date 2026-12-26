# Formalization status

No Lean proof of JSP-001047 is supplied in this version.

The intended target quantifies over smooth projective varieties over algebraically closed fields of characteristic zero and finite transcendence degree over the rationals. Starting from a rational Hodge class at one embedding, it must construct a de Rham class over the original field and the finite adelic realization. At every embedding, a single rational Hodge class must give both. The comparison maps, twists and geometric cohomology must agree with those of the original problem.

The [paper](../paper/absolute-hodge.pdf) separates the trace criterion from the geometric and arithmetic inputs. A formalization would need the actual comparison maps, spreading, invariant cycles, the finite-orbit argument and the proof of the trace condition. Treating these as assumptions would only give a conditional formal reduction.

The [static audit](../paper/audit_upstream.py) concerns an external source tree. It does not compile Lean, establish an axiom list or check any theorem in this project.
