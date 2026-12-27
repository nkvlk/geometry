module

public import Geometry.Ticket36.Lines
public import Geometry.Ticket36.Ruled
public import Geometry.Ticket36.Foci
import all Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option linter.style.header false

/-!
# Билет 36. Единственность уравнения квадрики (PDF 86–87).
Предыдущие утверждения собраны в Lines, Ruled и Foci.
-/

@[expose] public section
noncomputable section

open Real Matrix Geometry.Ticket31

namespace Geometry.Ticket36

variable {ι : Type*} [Fintype ι]

/-- Никакой сдвиг собственного линейного подпространства не содержит K. -/
def Spans (K : (ι → ℝ) → Prop) :=
  ∀ (A : ι → ℝ) (U : Submodule ℝ (ι → ℝ)), (∀ x, K x → x - A ∈ U) → U = ⊤

omit [Fintype ι] in
lemma secant (K : (ι → ℝ) → Prop) (full : Spans K) (pt : ∃ A, K A) (proper : ¬∀ x, K x) :
    ∃ A v, K A ∧ K (A + v) ∧ ¬∀ t : ℝ, K (A + t • v) := by
  by_contra! h
  obtain ⟨A, hA⟩ := pt
  have sm (r : ℝ) (u : ι → ℝ) (hu : K (A + u)) : K (A + r • u) := h A u hA hu r
  let U : Submodule ℝ (ι → ℝ) := {
    carrier := {u | K (A + u)}
    zero_mem' := by simpa using hA
    smul_mem' := fun r _ hu ↦ sm r _ hu
    add_mem' := by
      intro u v hu hv
      have e := h (A + u) (v - u) hu (by rw [add_assoc, add_sub_cancel]; exact hv) (1 / 2)
      rw [add_assoc] at e
      have k := sm 2 _ e
      change K (A + (u + v))
      rwa [show (2 : ℝ) • (u + (1 / 2 : ℝ) • (v - u)) = u + v by
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring] at k }
  have eq := full A U (by
    intro x hx
    change K (A + (x - A))
    rwa [add_sub_cancel])
  apply proper
  intro x
  have hx : x - A ∈ U := by rw [eq]; trivial
  change K (A + (x - A)) at hx
  rwa [add_sub_cancel] at hx

variable {Q R : Matrix ι ι ℝ} {d e : ι → ℝ} {c k : ℝ}

lemma not_all (h : Qᵀ = Q) (hn : Q ≠ 0) (d : ι → ℝ) (c : ℝ) :
    ¬∀ x, value Q d c x = 0 := by
  intro hz
  apply top_ne Q h hn
  apply MvPolynomial.funext
  intro v
  rw [eval_top, map_zero]
  exact ((contained h d 0 v c).mp fun _ ↦ hz _).1

lemma chord_exists (h : Qᵀ = Q) (hn : Q ≠ 0)
    (full : Spans (fun x ↦ value Q d c x = 0)) :
    ∃ A v, Chord Q d A v c 0 1 := by
  have proper := not_all h hn d c
  have pt : ∃ x, value Q d c x = 0 := by
    by_contra! he
    have eq := full 0 ⊥ (by intro x hx; exact (he x hx).elim)
    apply hn
    ext i j
    have z : Q i ∈ (⊥ : Submodule ℝ (ι → ℝ)) := by rw [eq]; trivial
    rw [Submodule.mem_bot] at z
    exact congrFun z j
  obtain ⟨A, v, hA, hv, hl⟩ := secant _ full pt proper
  exact ⟨A, v, zero_ne_one, by simpa using hA, by simpa using hv, hl⟩

/-- На параллельной прямой Φ линейна по t. Двух нулей достаточно. -/
lemma linear_zero (a b c l m n r s : ℝ) (ne : r ≠ s)
    (hr : poly2 a b c r = 0) (hs : poly2 a b c s = 0)
    (kr : poly2 l m n r = 0) (ks : poly2 l m n s = 0)
    (u v : ℝ) (h : u * a - v * l = 0) : u * c - v * n = 0 := by
  have e : u * b - v * m = 0 := by
    linear_combination u / 2 * vieta ne hr hs - v / 2 * vieta ne kr ks - (r + s) / 2 * h
  unfold poly2 at hr kr
  linear_combination u * hr - v * kr - r ^ 2 * h - 2 * r * e

def phi (Q R : Matrix ι ι ℝ) (d e : ι → ℝ) (c k u v : ℝ) (x : ι → ℝ) :=
  u * value Q d c x - v * value R e k x

lemma phi_line (h : Qᵀ = Q) (g : Rᵀ = R) (d e A w : ι → ℝ) (c k u v t : ℝ) :
    phi Q R d e c k u v (A + t • w) =
    poly2 (u * quad Q w - v * quad R w) (u * beta Q d A w - v * beta R e A w)
      (phi Q R d e c k u v A) t := by
  rw [phi, restrict h, restrict g, phi, poly2, poly2, poly2]
  ring

lemma propagate (h : Qᵀ = Q) (g : Rᵀ = R)
    (same : ∀ x, value Q d c x = 0 ↔ value R e k x = 0)
    (A w : ι → ℝ) (u v : ℝ) (ha : quad Q w ≠ 0)
    (cancel : u * quad Q w - v * quad R w = 0)
    (hd : 0 < beta Q d A w ^ 2 - quad Q w * value Q d c A) :
    phi Q R d e c k u v A = 0 := by
  obtain ⟨r, s, ne, hr, hs⟩ := two_roots _ _ _ ha hd
  have pass (t : ℝ) := same (A + t • w)
  simp only [restrict h, restrict g] at pass
  exact linear_zero _ _ _ _ _ _ _ _ ne hr hs ((pass r).mp hr) ((pass s).mp hs) u v cancel

/-- Из положительности дискриминанта в A получаем два близких параметра
противоположных знаков. Вместе с нулём они дают три корня ограничения Φ. -/
lemma everywhere (h : Qᵀ = Q) (g : Rᵀ = R)
    (same : ∀ x, value Q d c x = 0 ↔ value R e k x = 0)
    (A w : ι → ℝ) (u v : ℝ) (ha : quad Q w ≠ 0)
    (cancel : u * quad Q w - v * quad R w = 0)
    (hd : 0 < beta Q d A w ^ 2 - quad Q w * value Q d c A) (Y : ι → ℝ) :
    phi Q R d e c k u v Y = 0 := by
  let L (s : ℝ) := A + s • (Y - A)
  let D (s : ℝ) := beta Q d (L s) w ^ 2 - quad Q w * value Q d c (L s)
  have hc : Continuous D := by
    unfold D L beta value quad
    simp only [dotProduct, mulVec]
    fun_prop
  have pos : 0 < D 0 := by simpa [D, L] using hd
  obtain ⟨δ, hp, small⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds pos))
  have vanish (s : ℝ) (hs : |s| < δ) : phi Q R d e c k u v (L s) = 0 :=
    propagate h g same _ w u v ha cancel (small (by simpa [Real.dist_eq] using hs))
  simp only [L, phi_line h g] at vanish
  obtain ⟨p, q, r⟩ := three (by linarith) (by linarith) (by linarith)
    (vanish 0 (by simpa using hp)) (vanish (δ / 2) (by rw [abs_lt]; constructor <;> linarith))
    (vanish (-(δ / 2)) (by rw [abs_lt]; constructor <;> linarith))
  have z := (all_iff _ _ _).mpr ⟨p, q, r⟩ 1
  rwa [← phi_line h g, one_smul, add_sub_cancel] at z

/-- (36.17)–(36.18). Равенство в кольце многочленов. -/
theorem theorem36_11 (h : Qᵀ = Q) (g : Rᵀ = R) (hn : Q ≠ 0)
    (same : ∀ x, value Q d c x = 0 ↔ value R e k x = 0)
    (full : Spans (fun x ↦ value Q d c x = 0)) :
    ∃ l : ℝ, l ≠ 0 ∧ poly Q d c = MvPolynomial.C l * poly R e k := by
  obtain ⟨A, w, ne, h₀, h₁, notAll⟩ := chord_exists h hn full
  have hr := h₀
  have hs := h₁
  rw [restrict h] at hr hs
  have hv := vieta ne hr hs
  have ha : quad Q w ≠ 0 := by
    intro eq
    apply notAll
    rw [contained h]
    rw [eq] at hv
    exact ⟨eq, by linarith, by simpa [poly2] using hr⟩
  have hd : 0 < beta Q d A w ^ 2 - quad Q w * value Q d c A := by
    have hz : value Q d c A = 0 := by simpa [poly2] using hr
    rw [hz, mul_zero, sub_zero]
    apply sq_pos_of_ne_zero
    intro e
    apply ha
    rw [e] at hv
    linarith
  let M := A + (1 / 2 : ℝ) • w
  have hm : value Q d c M ≠ 0 := by
    intro z
    unfold M at z
    rw [restrict h] at z
    exact ha (three ne (by norm_num) (by norm_num) hr hs z).1
  have gm : value R e k M ≠ 0 := mt (same M).mpr hm
  let u := value R e k M
  let v := value Q d c M
  have zero (t : ℝ) (ht : value Q d c (A + t • w) = 0) :
      phi Q R d e c k u v (A + t • w) = 0 := by
    rw [phi, ht, (same _).mp ht, mul_zero, mul_zero, sub_zero]
  have mid : phi Q R d e c k u v (A + (1 / 2 : ℝ) • w) = 0 := sub_eq_zero.mpr (mul_comm u v)
  have f₀ := zero 0 h₀
  have f₁ := zero 1 h₁
  rw [phi_line h g] at f₀ f₁ mid
  have cancel := (three ne (by norm_num) (by norm_num) f₀ f₁ mid).1
  refine ⟨v / u, div_ne_zero hm gm, MvPolynomial.funext fun Y ↦ ?_⟩
  have eq := everywhere h g same A w u v ha cancel hd Y
  rw [map_mul, MvPolynomial.eval_C, eval_poly, eval_poly, div_mul_eq_mul_div, eq_div_iff gm]
  unfold phi at eq
  linear_combination eq

/-- Контрпример без гипотезы о собственном аффинном подпространстве.
Если отношения весов различны, пропорциональность невозможна. -/
lemma point_equations (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (ne : a * q ≠ b * p) :
    (∀ x y : ℝ, Ticket34.central a b 0 x y ↔ Ticket34.central p q 0 x y) ∧
    ¬∃ l : ℝ, ∀ x y : ℝ, a * x ^ 2 + b * y ^ 2 = l * (p * x ^ 2 + q * y ^ 2) := by
  have point (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (x y : ℝ) :
      Ticket34.central r s 0 x y ↔ x = 0 ∧ y = 0 := by
    unfold Ticket34.central
    constructor
    · intro z
      exact ⟨Ticket34.vanishes r x hr (by linarith [mul_nonneg hs.le (sq_nonneg y)]),
        Ticket34.vanishes s y hs (by linarith [mul_nonneg hr.le (sq_nonneg x)])⟩
    · rintro ⟨rfl, rfl⟩
      simp
  refine ⟨fun x y ↦ (point _ _ ha hb x y).trans (point _ _ hp hq x y).symm, ?_⟩
  rintro ⟨l, f⟩
  apply ne
  have hx : a = l * p := by simpa using f 1 0
  have hy : b = l * q := by simpa using f 0 1
  rw [hx, hy]
  ring

#print axioms theorem36_11

end Geometry.Ticket36
