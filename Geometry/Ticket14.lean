module

public import Mathlib.Analysis.InnerProductSpace.Defs
-- Для #print axioms загружаем и доказательство приватной леммы о неотрицательности расстояния.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- В учебном файле не используем лицензионную шапку исходников Mathlib.
set_option linter.style.header false

/-!
# Билет 14. Тождество параллелограмма

«Геометрия-билеты», с. 29–31 (страницы 30–32 файла PDF).

* `necessity` и `unique` — необходимость и единственность.
* `B` — формула (14.3). Её линейность доказываем от удвоения до предела.
* `sufficiency` — проверка всех аксиом для B.
* `theorem14_1` — критерий с единственностью. Знак ∃! означает «существует ровно одно».

V — произвольное вещественное нормированное пространство. Скалярное произведение
на нём заранее не задано. В Lean запись t • u означает умножение вектора u на число t.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Geometry.Ticket14

variable (V : Type*) [NormedAddCommGroup V]

/-- (14.1) Тождество параллелограмма. -/
def Parallelogram : Prop :=
  ∀ u v : V, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2

variable {V}

/-- Квадрат нормы. -/
def Q (u : V) : ℝ := ‖u‖ ^ 2

variable [NormedSpace ℝ V]

/-- Аксиомы (13.1) и требование, чтобы P порождало данную норму. -/
structure Compatible (P : V → V → ℝ) : Prop where
  nonneg (u : V) : 0 ≤ P u u
  definite (u : V) : P u u = 0 ↔ u = 0
  symm (u v : V) : P u v = P v u
  linear_left (u v w : V) (t : ℝ) : P (u + t • v) w = P u w + t * P v w
  norm_eq (u : V) : ‖u‖ = Real.sqrt (P u u)

/-! ## 1. Необходимость и единственность (с. 29) -/

section Necessity

variable {P : V → V → ℝ} (hP : Compatible P)
include hP

/-- Из симметрии получаем линейность по второму аргументу. -/
lemma Compatible.linear_right (u v w : V) (t : ℝ) :
    P w (u + t • v) = P w u + t * P w v := by
  rw [hP.symm, hP.linear_left, hP.symm u w, hP.symm v w]

lemma Compatible.diag (u : V) : P u u = Q u := by
  rw [Q, hP.norm_eq, Real.sq_sqrt (hP.nonneg u)]

/-- Раскрываем квадрат сразу для суммы и разности, взяв далее t = 1 и t = −1. -/
lemma Compatible.expand (u v : V) (t : ℝ) :
    Q (u + t • v) = Q u + 2 * t * P u v + t ^ 2 * Q v := by
  rw [← hP.diag, hP.linear_left, hP.linear_right, hP.linear_right,
    hP.symm v u, hP.diag u, hP.diag v]
  ring

lemma Compatible.sum_sq (u v : V) : Q (u + v) = Q u + 2 * P u v + Q v := by
  simpa using hP.expand u v 1

/-- Складываем два разложения. Смешанные члены сокращаются. -/
theorem necessity : Parallelogram V := by
  intro u v
  have hsub : Q (u - v) = Q u - 2 * P u v + Q v := by
    simpa [sub_eq_add_neg] using hP.expand u v (-1)
  change Q (u + v) + Q (u - v) = 2 * Q u + 2 * Q v
  rw [hP.sum_sq, hsub]
  ring

/-- (14.2) Первое разложение однозначно задаёт P через норму. -/
lemma polarization (u v : V) : P u v = (Q (u + v) - Q u - Q v) / 2 := by
  rw [hP.sum_sq]
  ring

theorem unique {R : V → V → ℝ} (hR : Compatible R) : P = R := by
  funext u v
  rw [polarization hP, polarization hR]

end Necessity

/-! ## 2. Восстановление произведения по норме (с. 29) -/

/-- (14.3) Пока B — просто функция двух векторов. -/
def B (u v : V) : ℝ := (Q (u + v) - Q u - Q v) / 2

lemma Q_smul (t : ℝ) (u : V) : Q (t • u) = t ^ 2 * Q u := by
  rw [Q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Q]

lemma B_self (u : V) : B u u = Q u := by
  rw [B, ← two_smul ℝ u, Q_smul]
  ring

lemma B_nonneg (u : V) : 0 ≤ B u u := by
  rw [B_self, Q]
  exact sq_nonneg _

lemma B_definite (u : V) : B u u = 0 ↔ u = 0 := by
  rw [B_self, Q, pow_eq_zero_iff (by decide : 2 ≠ 0), norm_eq_zero]

omit [NormedSpace ℝ V] in
lemma B_symm (u v : V) : B u v = B v u := by
  rw [B, B, add_comm u v]
  ring

/-! ## 3. Удвоение и аддитивность (с. 30) -/

section ParallelogramLaw

variable (h : Parallelogram V)
include h

omit [NormedSpace ℝ V] in
/-- Та же формула (14.1) в обозначениях Q. -/
lemma Q_add_sub (u v : V) :
    Q (u + v) + Q (u - v) = 2 * Q u + 2 * Q v :=
  h u v

lemma B_double_left (u v : V) : B ((2 : ℝ) • u) v = 2 * B u v := by
  -- В (14.1) подставляем u + v и u. Разность равна v.
  have step := Q_add_sub h (u + v) u
  rw [show u + v + u = (2 : ℝ) • u + v by rw [two_smul]; abel,
      add_sub_cancel_left] at step
  unfold B
  rw [Q_smul]
  linarith only [step]

lemma B_double_right (u v : V) : B u ((2 : ℝ) • v) = 2 * B u v := by
  rw [B_symm, B_double_left h, B_symm v u]

/-- (14.4) Удваиваем второй аргумент, пока аддитивность ещё не доказана. -/
lemma double_sum (u v w : V) :
    2 * B (u + v) w = (Q (u + v + (2 : ℝ) • w) - Q (u + v) - 4 * Q w) / 2 := by
  rw [← B_double_right h, B, Q_smul]
  ring

/-- Для суммы аргументов дважды используем тождество параллелограмма. -/
lemma B_add (u v w : V) : B (u + v) w = B u w + B v w := by
  -- Первый раз берём u + w и v + w. При вычитании w исчезает.
  have shifted := Q_add_sub h (u + w) (v + w)
  rw [show u + w + (v + w) = u + v + (2 : ℝ) • w by rw [two_smul]; abel,
      add_sub_add_right_eq_sub] at shifted
  -- Второй раз берём u и v, чтобы заменить Q(u − v) + Q(u + v).
  have original := Q_add_sub h u v
  have four : 4 * B (u + v) w =
      2 * (Q (u + w) - Q u - Q w) + 2 * (Q (v + w) - Q v - Q w) := by
    linarith only [double_sum h u v w, shifted, original]
  conv_rhs => unfold B
  linarith only [four]

/-! ## 4. Однородность для целых и рациональных множителей (с. 31) -/

lemma B_zero (v : V) : B 0 v = 0 := by
  have step := B_add h 0 0 v
  rw [zero_add] at step
  linarith only [step]

lemma B_neg (u v : V) : B (-u) v = -B u v := by
  have step := B_add h u (-u) v
  rw [add_neg_cancel, B_zero h] at step
  linarith only [step]

/-- Сначала доказываем формулу для 0, затем переходим от n к n + 1. -/
lemma B_nat (n : ℕ) (u v : V) : B ((n : ℝ) • u) v = n * B u v := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_smul, B_zero h, zero_mul]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, B_add h, ih, add_mul, one_mul]

/-- В Lean отрицательное целое имеет вид −(n + 1). -/
lemma B_int (m : ℤ) (u v : V) : B ((m : ℝ) • u) v = m * B u v := by
  cases m with
  | ofNat n =>
    change B (((n : ℤ) : ℝ) • u) v = ((n : ℤ) : ℝ) * B u v
    rw [Int.cast_natCast, B_nat h]
  | negSucc n => rw [Int.cast_negSucc, neg_smul, B_neg h, B_nat h, neg_mul]

/-- Для q = m/n сначала умножаем равенство на ненулевой знаменатель n. -/
lemma B_rat (q : ℚ) (u v : V) : B ((q : ℝ) • u) v = (q : ℝ) * B u v := by
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hnq : (q.den : ℝ) * (q : ℝ) = q.num := by
    rw [Rat.cast_def, mul_div_cancel₀ _ hn]
  apply mul_left_cancel₀ hn
  calc
    (q.den : ℝ) * B ((q : ℝ) • u) v
        = B ((q.den : ℝ) • (q : ℝ) • u) v := (B_nat h _ _ _).symm
    _ = B ((q.num : ℝ) • u) v := by rw [smul_smul, hnq]
    _ = (q.num : ℝ) * B u v := B_int h _ _ _
    _ = (q.den : ℝ) * ((q : ℝ) * B u v) := by rw [← mul_assoc, hnq]

end ParallelogramLaw

/-! ## 5. От рациональных множителей к вещественным (с. 31) -/

/-- По (13.4) разность норм по модулю не превосходит нормы разности. -/
lemma norm_bound (u v : V) (t t₀ : ℝ) :
    |‖t • u + v‖ - ‖t₀ • u + v‖| ≤ |t - t₀| * ‖u‖ := by
  calc
    _ ≤ ‖(t • u + v) - (t₀ • u + v)‖ := abs_norm_sub_norm_le _ _
    _ = ‖(t - t₀) • u‖ := by rw [add_sub_add_right_eq_sub, sub_smul]
    _ = _ := by rw [norm_smul, Real.norm_eq_abs]

/-- Правая часть оценки стремится к нулю при t → t₀. -/
lemma continuous_norm_line (u v : V) : Continuous (fun t : ℝ ↦ ‖t • u + v‖) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have bound_zero : Tendsto (fun t : ℝ ↦ |t - t₀| * ‖u‖) (𝓝 t₀) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ |t - t₀| * ‖u‖) :=
      (continuous_id.sub continuous_const).abs.mul continuous_const
    simpa using hc.tendsto t₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun t ↦ norm_nonneg _)
    (fun t ↦ by rw [Real.norm_eq_abs]; exact norm_bound u v t t₀) bound_zero

/-- Непрерывность B(tu,v) следует прямо из (14.3). -/
lemma continuous_B (u v : V) : Continuous (fun t : ℝ ↦ B (t • u) v) := by
  have h₁ := continuous_norm_line u v
  have h₂ : Continuous (fun t : ℝ ↦ ‖t • u‖) := by
    simpa using continuous_norm_line u 0
  exact (((h₁.pow 2).sub (h₂.pow 2)).sub (continuous_const (y := Q v))).div_const 2

/-- Для любого вещественного a выбираем последовательность рациональных qⱼ → a. -/
lemma rational_sequence (a : ℝ) :
    ∃ q : ℕ → ℚ, Tendsto (fun j ↦ (q j : ℝ)) atTop (𝓝 a) := by
  have dense : DenseRange (fun q : ℚ ↦ (q : ℝ)) := Rat.denseRange_cast
  obtain ⟨q, _, _, hq⟩ := dense.exists_seq_strictMono_tendsto Rat.cast_mono a
  exact ⟨q, hq⟩

/-- Пределы B(qⱼu,v) и qⱼ B(u,v) совпадают, так как совпадают все члены. -/
lemma B_real (h : Parallelogram V) (a : ℝ) (u v : V) :
    B (a • u) v = a * B u v := by
  obtain ⟨q, hq⟩ := rational_sequence a
  have left : Tendsto (fun j ↦ B ((q j : ℝ) • u) v) atTop (𝓝 (B (a • u) v)) :=
    ((continuous_B u v).tendsto a).comp hq
  have right : Tendsto (fun j ↦ B ((q j : ℝ) • u) v) atTop (𝓝 (a * B u v)) := by
    simp only [B_rat h]
    exact hq.mul_const (B u v)
  exact tendsto_nhds_unique left right

/-! ## 6. Завершение доказательства (с. 31) -/

/-- Получены в точности условия из определения 13.1 и равенство норм. -/
theorem sufficiency (h : Parallelogram V) : Compatible (B (V := V)) where
  nonneg := B_nonneg
  definite := B_definite
  symm := B_symm
  linear_left u v w t := by rw [B_add h, B_real h]
  norm_eq u := by rw [B_self, Q, Real.sqrt_sq (norm_nonneg u)]

/-- По симметрии B линейна и по второму аргументу. -/
lemma B_linear_right (h : Parallelogram V) (u v w : V) (t : ℝ) :
    B w (u + t • v) = B w u + t * B w v :=
  (sufficiency h).linear_right u v w t

/-- Критерий существования без предположения о единственности. -/
theorem criterion : (∃ P : V → V → ℝ, Compatible P) ↔ Parallelogram V := by
  constructor
  · rintro ⟨P, hP⟩
    exact necessity hP
  · intro h
    exact ⟨B, sufficiency h⟩

/-- Теорема 14.1. Согласованное с нормой скалярное произведение существует
и единственно тогда и только тогда, когда выполнено (14.1). -/
theorem theorem14_1 :
    (∃! P : V → V → ℝ, Compatible P) ↔ Parallelogram V := by
  constructor
  · intro h
    exact criterion.mp h.exists
  · intro h
    obtain ⟨P, hP⟩ := criterion.mpr h
    exact ⟨P, hP, fun _ hR ↦ unique hR hP⟩

/-- Для следующих билетов можно использовать B как скалярное произведение Mathlib.
Исходные норма и умножение на скаляры сохраняются. -/
@[instance_reducible]
def innerProductSpace (h : Parallelogram V) : InnerProductSpace ℝ V where
  toNormedSpace := inferInstance
  inner := B
  norm_sq_eq_re_inner u := (B_self u).symm
  conj_inner_symm u v := B_symm v u
  add_left := B_add h
  smul_left u v t := B_real h t u v

-- В Lean Infoview здесь видны все аксиомы, от которых зависит результат.
#print axioms theorem14_1
#print axioms innerProductSpace

end Geometry.Ticket14
