module

public import Geometry.Ticket21
public import Mathlib.Tactic.Abel
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 23. Двойное векторное произведение и тождество Якоби (PDF 48–49).
Формулу (22.5) получаем из (21.6) для построенного в билете 21 произведения.
-/

@[expose] public section
noncomputable section

open Module Geometry.Ticket21

namespace Geometry.Ticket23

open scoped RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (g : Frame V) (a b c : V)

lemma ext (h : ∀ i, ⟪g i, a⟫ = ⟪g i, b⟫) : a = b := by
  apply g.repr.injective
  ext i
  simp only [OrthonormalBasis.repr_apply_apply, h]

include g in
lemma dot :
    ⟪a, b⟫ = ⟪g 0, a⟫ * ⟪g 0, b⟫ + ⟪g 1, a⟫ * ⟪g 1, b⟫ + ⟪g 2, a⟫ * ⟪g 2, b⟫ := by
  calc
    _ = ⟪∑ i, g.repr a i • g i, b⟫ := by rw [g.sum_repr]
    _ = _ := by
      simp only [inner_add_left, real_inner_smul_left, OrthonormalBasis.repr_apply_apply,
        Fin.sum_univ_three]

/-- Вычисляем три определителя, подставляя в последний столбец оси базиса. -/
lemma components :
    ⟪g 0, cross g a b⟫ = ⟪g 1, a⟫ * ⟪g 2, b⟫ - ⟪g 2, a⟫ * ⟪g 1, b⟫ ∧
    ⟪g 1, cross g a b⟫ = ⟪g 2, a⟫ * ⟪g 0, b⟫ - ⟪g 0, a⟫ * ⟪g 2, b⟫ ∧
    ⟪g 2, cross g a b⟫ = ⟪g 0, a⟫ * ⟪g 1, b⟫ - ⟪g 1, a⟫ * ⟪g 0, b⟫ := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [real_inner_comm, cross_dot, coordinates]
    simp only [self, component g 0 1 (by decide), component g 1 0 (by decide),
      component g 0 2 (by decide), component g 2 0 (by decide),
      component g 1 2 (by decide), component g 2 1 (by decide)]
    ring

lemma skew : cross g a b = -cross g b a := by
  symm
  apply (by_volume g a b _).mpr
  intro z
  rw [inner_neg_left, cross_dot, coordinates, coordinates]
  ring

/-- (23.1). В каждой координате добавленные два одночлена сокращаются. -/
lemma right_nested : cross g a (cross g b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c := by
  obtain ⟨d₁, d₂, d₃⟩ := components g b c
  obtain ⟨u₁, u₂, u₃⟩ := components g a (cross g b c)
  apply ext g
  intro i
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, dot g a c, dot g a b]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · rw [u₁, d₂, d₃]
    ring
  · rw [u₂, d₁, d₃]
    ring
  · rw [u₃, d₁, d₂]
    ring

lemma left_nested : cross g (cross g a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a := by
  rw [skew, right_nested, neg_sub, real_inner_comm a c, real_inner_comm b c]

theorem theorem23_1 :
    cross g a (cross g b c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c ∧
    cross g (cross g a b) c = ⟪a, c⟫ • b - ⟪b, c⟫ • a :=
  ⟨right_nested g a b c, left_nested g a b c⟩

lemma spans :
    cross g a (cross g b c) ∈ Submodule.span ℝ ({b, c} : Set V) ∧
    cross g (cross g a b) c ∈ Submodule.span ℝ ({a, b} : Set V) := by
  rw [right_nested, left_nested]
  constructor <;> apply Submodule.sub_mem <;> apply Submodule.smul_mem <;>
    apply Submodule.subset_span <;> simp

/-- Разные скобки действительно дают разные результаты уже при a = b = g₁. -/
lemma brackets :
    cross g (g 0) (cross g (g 0) (g 1)) ≠ cross g (cross g (g 0) (g 0)) (g 1) := by
  rw [right_nested, left_nested, component g 0 1 (by decide), self]
  simp [g.orthonormal.ne_zero 1]

theorem theorem23_2 :
    cross g a (cross g b c) + cross g b (cross g c a) + cross g c (cross g a b) = 0 := by
  rw [right_nested, right_nested, right_nested,
    real_inner_comm a b, real_inner_comm a c, real_inner_comm b c]
  abel

lemma jacobi_left :
    cross g (cross g a b) c + cross g (cross g b c) a + cross g (cross g c a) b = 0 := by
  rw [skew g (cross g a b) c, skew g (cross g b c) a, skew g (cross g c a) b,
    ← neg_add, ← neg_add, theorem23_2, neg_zero]

#print axioms theorem23_1
#print axioms theorem23_2
#print axioms jacobi_left

end Geometry.Ticket23
