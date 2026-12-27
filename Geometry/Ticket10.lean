module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators

set_option linter.style.header false

/-!
# Билет 10. Аффинные подпространства и барицентрические координаты (PDF 23–24).
Точки P и векторы V имеют разные типы. Запись Y -ᵥ X означает вектор XY,
а u +ᵥ X означает конец вектора u с началом X.
-/

@[expose] public section
noncomputable section

open Module Set

namespace Geometry.Ticket10

variable {K V P ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- Ограничение аффинных аксиом на непустое множество S. -/
structure Affine (S : Set P) (U : Submodule K V) : Prop where
  inhabited : S.Nonempty
  diff : ∀ X ∈ S, ∀ Y ∈ S, Y -ᵥ X ∈ U
  endpoint : ∀ X ∈ S, ∀ u ∈ U, ∃! Y : P, Y ∈ S ∧ Y -ᵥ X = u
  triangle : ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, (Z -ᵥ Y : V) + (Y -ᵥ X) = Z -ᵥ X

def translate (O : P) (U : Submodule K V) : Set P := {X | ∃ u ∈ U, u +ᵥ O = X}

theorem theorem10_1 {S : Set P} {U : Submodule K V} (h : Affine S U) {O : P} (ho : O ∈ S) :
    S = translate O U ∧ (U : Set V) = {u | ∃ X ∈ S, ∃ Y ∈ S, Y -ᵥ X = u} := by
  constructor
  · ext X
    constructor
    · intro hx
      exact ⟨_, h.diff O ho X hx, vsub_vadd _ _⟩
    rintro ⟨u, hu, rfl⟩
    obtain ⟨Y, ⟨hy, rfl⟩, _⟩ := h.endpoint O ho u hu
    rwa [vsub_vadd]
  ext u
  constructor
  · intro hu
    exact ⟨O, ho, (h.endpoint O ho u hu).exists⟩
  rintro ⟨X, hx, Y, hy, rfl⟩
  exact h.diff _ hx _ hy

lemma converse (O : P) (U : Submodule K V) : Affine (translate O U) U where
  inhabited := ⟨O, 0, U.zero_mem, zero_vadd _ _⟩
  diff := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [vadd_vsub_vadd_cancel_right]
    exact U.sub_mem hv hu
  endpoint := by
    rintro _ ⟨u, hu, rfl⟩ w hw
    refine ⟨w +ᵥ u +ᵥ O, ⟨⟨w + u, U.add_mem hw hu, (vadd_vadd _ _ _).symm⟩,
      vadd_vsub _ _⟩, ?_⟩
    rintro Y ⟨_, hy⟩
    rw [← hy, vsub_vadd]
  triangle _ _ _ _ _ _ := vsub_add_vsub_cancel _ _ _

section Weights

variable [Fintype ι] (X : ι → P) (l : ι → K)

def moment (O : P) : V := ∑ i, l i • (X i -ᵥ O)

def combine (O : P) : P := moment X l O +ᵥ O

/-- Общая формула при произвольной сумме коэффициентов. -/
lemma change (O Q : P) :
    moment X l Q = moment X l O + (∑ i, l i) • (O -ᵥ Q) := by
  unfold moment
  rw [Finset.sum_smul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_add, vsub_add_vsub_cancel]

theorem theorem10_2 (hl : ∑ i, l i = 1) (O Q : P) : combine X l Q = combine X l O := by
  rw [combine, change X l O Q, hl, one_smul, ← vadd_vadd, vsub_vadd, combine]

lemma zero_sum (hl : ∑ i, l i = 0) (O Q : P) : moment X l Q = moment X l O := by
  rw [change X l O Q, hl, zero_smul, add_zero]

lemma difference (m : ι → K) (hl : ∑ i, l i = 1) (hm : ∑ i, m i = 1) (O Q : P) :
    combine X l O -ᵥ combine X m O = moment X (l - m) Q := by
  have hz : ∑ i, (l - m) i = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hl, hm, sub_self]
  rw [zero_sum X _ hz O Q, combine, combine, vadd_vsub_vadd_cancel_right]
  simp only [moment, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

end Weights

/-- (10.3). В определении берём только конечные непустые наборы. -/
def hull (K : Type*) [Field K] [Module K V] (S : Set P) (O : P) : Set P :=
  {Y | ∃ (n : ℕ) (X : Fin (n + 1) → P) (l : Fin (n + 1) → K),
    (∀ i, X i ∈ S) ∧ (∑ i, l i) = 1 ∧ combine X l O = Y}

lemma hull_independent (K : Type*) [Field K] [Module K V] (S : Set P) (O Q : P) :
    hull K S O = hull K S Q := by
  ext Y
  constructor <;> rintro ⟨n, X, l, hx, hl, rfl⟩
  · exact ⟨n, X, l, hx, hl, theorem10_2 X l hl O Q⟩
  · exact ⟨n, X, l, hx, hl, theorem10_2 X l hl Q O⟩

variable {n : ℕ} (X : Fin (n + 1) → P) (b : Basis (Fin n) K V)
  (hb : ∀ i : Fin n, b i = X i.succ -ᵥ X 0)

include hb in
/-- При начале X₀ первое слагаемое в (10.2) равно нулю. -/
lemma reduce (l : Fin (n + 1) → K) :
    moment X l (X 0) = ∑ i : Fin n, l i.succ • b i := by
  rw [moment, Fin.sum_univ_succ, vsub_self, smul_zero, zero_add]
  simp only [hb]

def weights (Y : P) : Fin (n + 1) → K :=
  let m := b.repr (Y -ᵥ X 0)
  Fin.cons (1 - ∑ i, m i) (fun i ↦ m i)

lemma weights_sum (Y : P) : ∑ i, weights X b Y i = 1 := by
  simp [weights, Fin.sum_univ_succ]

include hb in
lemma reconstruct (Y : P) : combine X (weights X b Y) (X 0) = Y := by
  rw [combine, reduce X b hb]
  simp only [weights, Fin.cons_succ, Basis.sum_repr, vsub_vadd]

include hb in
lemma unique (l m : Fin (n + 1) → K) (hl : ∑ i, l i = 1) (hm : ∑ i, m i = 1)
    (eq : combine X l (X 0) = combine X m (X 0)) : l = m := by
  have e := congrArg (fun Z : P ↦ Z -ᵥ X 0) eq
  simp only [combine, vadd_vsub, reduce X b hb] at e
  have zero : ∑ i : Fin n, (l i.succ - m i.succ) • b i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, e, sub_self]
  have tail (i : Fin n) : l i.succ = m i.succ :=
    sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp b.linearIndependent) _ zero i)
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ] at hl hm
    simp only [tail] at hl
    exact add_right_cancel (hl.trans hm.symm)
  | succ j => exact tail j

include hb in
/-- Утверждение 10.3. Начало O произвольно. -/
theorem theorem10_3 (Y O : P) :
    ∃! l : Fin (n + 1) → K, (∑ i, l i) = 1 ∧ combine X l O = Y := by
  have hl := weights_sum X b Y
  have hr := reconstruct X b hb Y
  refine ⟨weights X b Y, ⟨hl, (theorem10_2 _ _ hl (X 0) O).trans hr⟩, ?_⟩
  rintro m ⟨hm, he⟩
  exact unique X b hb m _ hm hl ((theorem10_2 X m hm O (X 0)).trans (he.trans hr.symm))

#print axioms theorem10_1
#print axioms converse
#print axioms theorem10_2
#print axioms theorem10_3
#print axioms difference

end Geometry.Ticket10
