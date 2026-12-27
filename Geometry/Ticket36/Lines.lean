module

public import Geometry.Ticket34
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 36. Пересечения, хорды, диаметры и касательные (PDF 76–78, 81).
-/

@[expose] public section
noncomputable section

open Real Matrix Geometry.Ticket31

namespace Geometry.Ticket36

def poly2 (a b c t : ℝ) := a * t ^ 2 + 2 * b * t + c

lemma discriminant (a b c t : ℝ) (ha : a ≠ 0) :
    poly2 a b c t = 0 ↔ (a * t + b) ^ 2 = b ^ 2 - a * c := by
  rw [← mul_eq_zero_iff_left ha]
  unfold poly2
  constructor <;> intro h <;> linarith

lemma roots (a b c : ℝ) (ha : a ≠ 0) (hd : 0 ≤ b ^ 2 - a * c) (t : ℝ) :
    poly2 a b c t = 0 ↔ t = (-b + √(b ^ 2 - a * c)) / a ∨
      t = (-b - √(b ^ 2 - a * c)) / a := by
  rw [discriminant a b c t ha, ← sq_sqrt hd, sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt hd,
    eq_div_iff ha, eq_div_iff ha]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

lemma two_roots (a b c : ℝ) (ha : a ≠ 0) (hd : 0 < b ^ 2 - a * c) :
    ∃ r s, r ≠ s ∧ poly2 a b c r = 0 ∧ poly2 a b c s = 0 := by
  refine ⟨_, _, ?_, (roots a b c ha hd.le _).mpr (.inl rfl),
    (roots a b c ha hd.le _).mpr (.inr rfl)⟩
  intro e
  have := (div_left_inj₀ ha).mp e
  linarith [sqrt_pos.mpr hd]

lemma vieta {a b c r s : ℝ} (ne : r ≠ s) (hr : poly2 a b c r = 0)
    (hs : poly2 a b c s = 0) : a * (r + s) + 2 * b = 0 := by
  apply (mul_eq_zero.mp (show (r - s) * (a * (r + s) + 2 * b) = 0 by
    unfold poly2 at *
    linear_combination hr - hs)).resolve_left (sub_ne_zero.mpr ne)

lemma three {a b c r s t : ℝ} (rs : r ≠ s) (rt : r ≠ t) (st : s ≠ t)
    (hr : poly2 a b c r = 0) (hs : poly2 a b c s = 0) (ht : poly2 a b c t = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h := vieta rs hr hs
  have k := vieta rt hr ht
  have ha := (mul_eq_zero.mp (show a * (s - t) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr st)
  subst a
  unfold poly2 at hr
  have hb : b = 0 := by linarith
  subst b
  exact ⟨rfl, rfl, by linarith⟩

lemma all_iff (a b c : ℝ) : (∀ t, poly2 a b c t = 0) ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    exact three (by norm_num) (by norm_num) (by norm_num) (h 0) (h 1) (h 2)
  · rintro ⟨rfl, rfl, rfl⟩ t
    simp [poly2]

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} {d A u : ι → ℝ} {c : ℝ}

def beta (Q : Matrix ι ι ℝ) (d A u : ι → ℝ) := (Q *ᵥ A + d) ⬝ᵥ u

lemma restrict (h : Qᵀ = Q) (d A u : ι → ℝ) (c t : ℝ) :
    value Q d c (A + t • u) = poly2 (quad Q u) (beta Q d A u) (value Q d c A) t := by
  rw [Ticket34.shift Q d A c h]
  simp only [poly2, quad, beta, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [Fintype ι] in
lemma parametrization (hu : u ≠ 0) (A : ι → ℝ) :
    Function.Injective (fun t : ℝ ↦ A + t • u) := by
  intro r s h
  exact (smul_left_injective ℝ hu) (add_left_cancel h)

theorem theorem36_1 (h : Qᵀ = Q) (d A u : ι → ℝ) (c : ℝ) :
    (∀ t : ℝ, value Q d c (A + t • u) = 0) ∨
    ∃ r s : ℝ, ∀ t : ℝ, value Q d c (A + t • u) = 0 → t = r ∨ t = s := by
  simp only [restrict h]
  generalize quad Q u = a
  generalize beta Q d A u = b
  generalize value Q d c A = k
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hk : k = 0
      · exact .inl (by simp [poly2, hk])
      · exact .inr ⟨0, 0, by simp [poly2, hk]⟩
    refine .inr ⟨-k / (2 * b), 0, fun t ht ↦ .inl ?_⟩
    rw [eq_div_iff (mul_ne_zero two_ne_zero hb)]
    unfold poly2 at ht
    linarith
  rcases le_or_gt 0 (b ^ 2 - a * k) with hd | hd
  · exact .inr ⟨_, _, fun t ↦ (roots _ _ _ ha hd t).mp⟩
  refine .inr ⟨0, 0, fun t ht ↦ ?_⟩
  rw [discriminant _ _ _ _ ha] at ht
  linarith [sq_nonneg (a * t + b)]

lemma contained (h : Qᵀ = Q) (d A u : ι → ℝ) (c : ℝ) :
    (∀ t : ℝ, value Q d c (A + t • u) = 0) ↔
    quad Q u = 0 ∧ beta Q d A u = 0 ∧ value Q d c A = 0 := by
  simp only [restrict h, all_iff]

/-- Две точки на прямой, не содержащейся целиком в квадрике. -/
def Chord (Q : Matrix ι ι ℝ) (d A u : ι → ℝ) (c r s : ℝ) :=
  r ≠ s ∧ value Q d c (A + r • u) = 0 ∧ value Q d c (A + s • u) = 0 ∧
    ¬∀ t : ℝ, value Q d c (A + t • u) = 0

lemma diameter (h : Qᵀ = Q) (d A u : ι → ℝ) :
    beta Q d A u = A ⬝ᵥ Q *ᵥ u + d ⬝ᵥ u := by
  rw [beta, add_dotProduct, dotProduct_comm (Q *ᵥ A), symmetry Q h]

theorem theorem36_2 (h : Qᵀ = Q) {r s : ℝ} (hc : Chord Q d A u c r s) :
    Q *ᵥ u ≠ 0 ∧ (r + s) / 2 = -beta Q d A u / quad Q u ∧
      (A + ((r + s) / 2) • u) ⬝ᵥ Q *ᵥ u = -(d ⬝ᵥ u) := by
  obtain ⟨ne, hr, hs, notAll⟩ := hc
  rw [restrict h] at hr hs
  have v := vieta ne hr hs
  have ha : quad Q u ≠ 0 := by
    intro hz
    apply notAll
    rw [contained h]
    have hb : beta Q d A u = 0 := by rw [hz] at v; linarith
    exact ⟨hz, hb, by simpa [poly2, hz, hb] using hr⟩
  refine ⟨fun hz ↦ ha (by rw [quad, hz, dotProduct_zero]), ?_, ?_⟩
  · rw [eq_div_iff ha]
    linarith
  rw [diameter h, quad] at v
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

theorem theorem36_3 (h : Qᵀ = Q) (d A u : ι → ℝ) :
    (∀ x, (x - A) ⬝ᵥ Q *ᵥ u = 0 ↔ x ⬝ᵥ Q *ᵥ u = -(d ⬝ᵥ u)) ↔ beta Q d A u = 0 := by
  rw [diameter h, add_eq_zero_iff_eq_neg]
  constructor
  · intro e
    exact (e A).mp (by simp)
  intro e x
  rw [sub_dotProduct, sub_eq_zero, e]

/-- (36.4) Общее доказательство для двух диаметров плоскости и двух
пересекающихся прямых в пространстве. D содержит направления всех задающих
их плоскостей. Единственность точки пересечения исключает ядро Q. -/
theorem theorem36_4 (h : Qᵀ = Q) (c : ℝ) (D : Set (ι → ℝ))
    (meet : ∀ u ∈ D, beta Q d A u = 0)
    (unique : ∀ x, (∀ u ∈ D, beta Q d x u = 0) → x = A) :
    Q *ᵥ A + d = 0 ∧ Ticket34.Center Q d A c := by
  classical
  have inj : Function.Injective Q.mulVec := by
    intro x y he
    have e := unique (A + (x - y)) (by
      intro u hu
      simpa only [beta, mulVec_add, mulVec_sub, he, sub_self, add_zero] using meet u hu)
    exact sub_eq_zero.mp (add_left_cancel (e.trans (add_zero A).symm))
  obtain ⟨H, e⟩ := mulVec_surjective_iff_isUnit.mpr (mulVec_injective_iff_isUnit.mp inj) (-d)
  have eq := unique H (by intro u _; simp [beta, e])
  subst H
  have n : Q *ᵥ A + d = 0 := by rw [e, neg_add_cancel]
  exact ⟨n, (Ticket34.theorem34_1 Q d A c h).1 n⟩

theorem theorem36_7 (h : Qᵀ = Q) (hb : value Q d c A = 0) (ht : beta Q d A u = 0) :
    (∀ t : ℝ, value Q d c (A + t • u) = 0) ∨
    (∀ t : ℝ, value Q d c (A + t • u) = 0 ↔ t = 0) := by
  by_cases e : quad Q u = 0
  · exact .inl ((contained h _ _ _ _).mpr ⟨e, ht, hb⟩)
  right
  intro t
  simp [restrict h, poly2, hb, ht, e]

/-- Прямая через A с направлением u. -/
def through (A u : ι → ℝ) : Set (ι → ℝ) := Set.range fun t : ℝ ↦ A + t • u

omit [Fintype ι] in
lemma through_point {x : ι → ℝ} (ne : x ≠ A) (hx : x ∈ through A u) :
    through A u = through A (x - A) := by
  obtain ⟨t, rfl⟩ := hx
  have ht : t ≠ 0 := by intro e; simp [e] at ne
  rw [add_sub_cancel_left]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s / t, by dsimp only; rw [smul_smul, div_mul_cancel₀ _ ht]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s * t, by dsimp only; rw [smul_smul]⟩

/-- Две различные прямые через A имеют только одну общую точку.
Каждая задана семейством условий (36.4), из одного или двух уравнений. -/
lemma distinct_diameters (h : Qᵀ = Q) (c : ℝ) (D F : Set (ι → ℝ)) (v w : ι → ℝ)
    (first : ∀ x, (∀ u ∈ D, beta Q d x u = 0) ↔ x ∈ through A v)
    (second : ∀ x, (∀ u ∈ F, beta Q d x u = 0) ↔ x ∈ through A w)
    (ne : through A v ≠ through A w) : Ticket34.Center Q d A c := by
  apply (theorem36_4 (d := d) (A := A) h c (D ∪ F) ?_ ?_).2
  · intro u hu
    rcases hu with hu | hu
    · exact (first A).mpr ⟨0, by simp⟩ u hu
    · exact (second A).mpr ⟨0, by simp⟩ u hu
  intro x hx
  by_contra e
  have hv := (first x).mp (fun u hu ↦ hx u (.inl hu))
  have hw := (second x).mp (fun u hu ↦ hx u (.inr hu))
  exact ne ((through_point e hv).trans (through_point e hw).symm)

lemma tangent_plane (Q : Matrix ι ι ℝ) (d A x : ι → ℝ) (ne : x ≠ A) :
    beta Q d A (x - A) = 0 ↔
      ∃ u : ι → ℝ, u ≠ 0 ∧ beta Q d A u = 0 ∧ x ∈ through A u := by
  constructor
  · intro e
    exact ⟨_, sub_ne_zero.mpr ne, e, 1, by dsimp only; rw [one_smul, add_sub_cancel]⟩
  rintro ⟨u, _, hu, t, rfl⟩
  rw [add_sub_cancel_left, beta, dotProduct_smul, ← beta, hu, smul_zero]

/-- Центр на самой квадрике. Вместо перехода к пределу в ортогональном
направлении достаточно двух возмущений u + v и u − v и тождества формы. -/
lemma singular (h : Qᵀ = Q) (hn : Q ≠ 0) (hb : value Q d c A = 0) :
    Ticket34.Center Q d A c ↔ Q *ᵥ A + d = 0 := by
  refine ⟨?_, (Ticket34.theorem34_1 Q d A c h).1⟩
  intro center
  have off (v : ι → ℝ) (hv : beta Q d A v ≠ 0) : quad Q v = 0 := by
    by_contra ha
    let t := -(2 * beta Q d A v) / quad Q v
    have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hv)) ha
    have eq : quad Q v * t = -(2 * beta Q d A v) := mul_div_cancel₀ _ ha
    have hp : value Q d c (A + t • v) = 0 := by
      rw [restrict h, poly2, hb]
      linear_combination t * eq
    have hm := center _ hp
    rw [sub_eq_add_neg, ← neg_smul, restrict h, poly2, hb] at hm
    exact (mul_ne_zero hv ht) (by nlinarith [congrArg (fun x ↦ x * t) eq])
  classical
  by_contra n
  obtain ⟨i, hi⟩ := Function.ne_iff.mp n
  let v : ι → ℝ := Pi.single i 1
  have hv : beta Q d A v ≠ 0 := by simpa [beta, v] using hi
  apply Ticket31.top_ne Q h hn
  apply MvPolynomial.funext
  intro u
  rw [Ticket31.eval_top, map_zero]
  by_cases hu : beta Q d A u = 0
  · have hp := off (u + v) (by rw [beta, dotProduct_add, ← beta, ← beta, hu, zero_add]; exact hv)
    have hm := off (u - v) (by
      rw [beta, dotProduct_sub, ← beta, ← beta, hu, zero_sub]
      exact neg_ne_zero.mpr hv)
    have eq := off v hv
    simp only [quad, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
      dotProduct_sub] at hp hm eq ⊢
    linarith
  exact off _ hu

#print axioms theorem36_1
#print axioms theorem36_2
#print axioms theorem36_3
#print axioms distinct_diameters
#print axioms theorem36_7
#print axioms singular

end Geometry.Ticket36
