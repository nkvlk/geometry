module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option linter.style.header false

/-!
# Билет 06. Линейные комбинации и критерии базиса (PDF 16–17).
Коэффициенты имеют конечный носитель даже у бесконечной системы.
-/

@[expose] public section
noncomputable section

open Set

namespace Geometry.Ticket06

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Значение суммы с произвольной полной расстановкой скобок. -/
inductive Brackets : List V → V → Prop
  | one (x : V) : Brackets [x] x
  | join {l r : List V} {x y : V} : Brackets l x → Brackets r y →
      Brackets (l ++ r) (x + y)

lemma blocks (l r : List V) : (l ++ r).sum = l.sum + r.sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, List.sum_cons, List.sum_cons, ih, add_assoc]

lemma parentheses {l : List V} {x : V} (h : Brackets l x) : l.sum = x := by
  induction h with
  | one => simp
  | join _ _ hl hr => rw [blocks, hl, hr]

open Finsupp

/-- Вычитаем нормированную нулевую комбинацию из единичной.
При i ≠ j получаем коэффициент −λᵢ/λⱼ, при i = j получаем нуль. -/
def isolate (f : ι →₀ K) (j : ι) : ι →₀ K := single j 1 - (f j)⁻¹ • f

lemma isolate_self (f : ι →₀ K) (j : ι) (hj : f j ≠ 0) : isolate f j j = 0 := by
  simp [isolate, hj]

lemma isolate_other (f : ι →₀ K) {i j : ι} (h : i ≠ j) : isolate f j i = -(f i / f j) := by
  simp [isolate, single_eq_of_ne h, div_eq_mul_inv, mul_comm]

lemma isolate_eq (v : ι → V) (f : ι →₀ K) (j : ι) (h : linearCombination K v f = 0) :
    linearCombination K v (isolate f j) = v j := by
  simp [isolate, h]

/-- (6.2). Система может иметь повторяющиеся векторы на разных позициях. -/
theorem theorem6_1 (K : Type*) [Field K] [Module K V] (v : ι → V) :
    ¬LinearIndependent K v ↔
      ∃ (j : ι) (f : ι →₀ K), f j = 0 ∧ linearCombination K v f = v j := by
  rw [linearIndependent_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨f, hf, ne⟩ := h
    have ex : ∃ j, f j ≠ 0 := by
      by_contra! hz
      exact ne (Finsupp.ext hz)
    obtain ⟨j, hj⟩ := ex
    exact ⟨j, isolate f j, isolate_self _ _ hj, isolate_eq v f j hf⟩
  rintro ⟨j, f, hz, he⟩ h
  have eq := h (single j 1 - f) (by simp [he])
  have := DFunLike.congr_fun eq j
  simp [hz] at this

/-- Для множества W продолжаем коэффициенты нулями вне W. -/
def On (W : Set V) (f : V →₀ K) := ∀ i ∉ W, f i = 0

variable (K : Type*) [Field K] [Module K V]

def Independent (W : Set V) :=
  ∀ f : V →₀ K, On W f → linearCombination K id f = 0 → f = 0

def Generates (W : Set V) :=
  ∀ x : V, ∃ f : V →₀ K, On W f ∧ linearCombination K id f = x

def UniqueCoords (W : Set V) :=
  ∀ x : V, ∃! f : V →₀ K, On W f ∧ linearCombination K id f = x

def MaximalFree (W : Set V) :=
  Independent K W ∧ ∀ T, W ⊆ T → Independent K T → T ⊆ W

def MinimalGenerating (W : Set V) :=
  Generates K W ∧ ∀ T, T ⊆ W → Generates K T → W ⊆ T

variable {K} {W T : Set V}

omit [AddCommGroup V] [Module K V] in
lemma On.mono {f : V →₀ K} (h : On W f) (s : W ⊆ T) : On T f :=
  fun i hi ↦ h i (fun hw ↦ hi (s hw))

lemma redundant (h : Independent K W) {w : V} (hw : w ∈ W) (f : V →₀ K)
    (hf : On W f) (hz : f w = 0) (he : linearCombination K id f = w) : False := by
  have eq := h (single w 1 - f) (by
    intro i hi
    have ne : i ≠ w := fun e ↦ hi (e.symm ▸ hw)
    simp [single_eq_of_ne ne, hf i hi]) (by simp [he])
  have := DFunLike.congr_fun eq w
  simp [hz] at this

lemma unique_iff : UniqueCoords K W ↔ Independent K W ∧ Generates K W := by
  constructor
  · intro h
    refine ⟨fun f hf he ↦ (h 0).unique ⟨hf, he⟩ ⟨fun _ _ ↦ rfl, map_zero _⟩,
      fun x ↦ (h x).exists⟩
  rintro ⟨hi, hg⟩ x
  obtain ⟨f, hf, he⟩ := hg x
  refine ⟨f, ⟨hf, he⟩, ?_⟩
  rintro g ⟨hg', he'⟩
  exact sub_eq_zero.mp (hi (g - f) (fun i h ↦ by simp [hf i h, hg' i h])
    (by rw [map_sub, he, he', sub_self]))

/-- Если w не выражается через W, его можно присоединить. -/
lemma insert_free (hi : Independent K W) (w : V)
    (miss : ¬∃ f : V →₀ K, On W f ∧ linearCombination K id f = w) :
    Independent K (insert w W) := by
  intro f hf he
  by_cases hw : f w = 0
  · apply hi _ _ he
    intro i h
    by_cases e : i = w
    · rwa [e]
    exact hf _ (by simp [e, h])
  apply False.elim
  apply miss
  refine ⟨isolate f w, ?_, isolate_eq id f w he⟩
  intro i h
  by_cases e : i = w
  · exact e.symm ▸ isolate_self f w hw
  rw [isolate_other f e, hf i (by simp [e, h]), zero_div, neg_zero]

lemma maximal_iff : MaximalFree K W ↔ Independent K W ∧ Generates K W := by
  constructor
  · rintro ⟨hi, max⟩
    refine ⟨hi, fun w ↦ ?_⟩
    by_contra miss
    have hw := max _ (subset_insert w W) (insert_free hi w miss) (mem_insert w W)
    apply miss
    refine ⟨single w 1, ?_, by simp⟩
    intro i h
    exact single_eq_of_ne (fun e ↦ h (e.symm ▸ hw))
  rintro ⟨hi, hg⟩
  refine ⟨hi, ?_⟩
  intro T ht free w hw
  by_contra out
  obtain ⟨f, hf, he⟩ := hg w
  exact redundant free hw f (hf.mono ht) (hf w out) he

/-- Подстановка вместо w во все разложения. Вычитаем кратное нулевого
соотношения так, чтобы коэффициент при w стал нулевым. -/
lemma remove (hg : Generates K W) (f : V →₀ K) (hf : On W f)
    (he : linearCombination K id f = 0) {w : V} (hw : f w ≠ 0) :
    Generates K (W \ {w}) := by
  intro x
  obtain ⟨g, h, e⟩ := hg x
  refine ⟨g - (g w / f w) • f, ?_, by simp [e, he]⟩
  intro i out
  by_cases eq : i = w
  · subst i
    simp [div_mul_cancel₀ _ hw]
  have hi : i ∉ W := fun hin ↦ out ⟨hin, eq⟩
  simp [hf i hi, h i hi]

lemma minimal_iff : MinimalGenerating K W ↔ Independent K W ∧ Generates K W := by
  constructor
  · rintro ⟨hg, min⟩
    refine ⟨?_, hg⟩
    intro f hf he
    apply Finsupp.ext
    intro i
    by_contra ne
    have hi : i ∈ W := by
      by_contra out
      exact ne (hf i out)
    exact (min _ sdiff_subset (remove hg f hf he ne) hi).2 rfl
  rintro ⟨hi, hg⟩
  refine ⟨hg, ?_⟩
  intro T ht gen w hw
  by_contra out
  obtain ⟨f, hf, he⟩ := gen w
  exact redundant hi hw f (hf.mono ht) (hf w out) he

/-- 6.2. Все три равносильности проходят через свойство 4. -/
theorem theorem6_2 (K : Type*) [Field K] [Module K V] (W : Set V) :
    (UniqueCoords K W ↔ MaximalFree K W) ∧
    (UniqueCoords K W ↔ MinimalGenerating K W) ∧
    (UniqueCoords K W ↔ Independent K W ∧ Generates K W) :=
  ⟨unique_iff.trans maximal_iff.symm, unique_iff.trans minimal_iff.symm, unique_iff⟩

#print axioms theorem6_1
#print axioms theorem6_2

end Geometry.Ticket06
