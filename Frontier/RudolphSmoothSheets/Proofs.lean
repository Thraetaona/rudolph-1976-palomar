module

public import Frontier.RudolphSmoothSheets.Statements
public import Frontier.RudolphSmoothBranch.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSmoothSheets
noncomputable section
open Frontier.RudolphSmoothBranch Polynomial
open scoped Classical

private def Stabilizes (m : ℕ) (a : ℕ → ℂ) (last e : ℕ) :=
  ∀ ζ : ℂ, ζ^e = 1 ↔ ζ^m = 1 ∧ ∀ n ≤ last, a n * ζ^n = a n

private lemma previous {m e last base : ℕ} {a : ℕ → ℂ} {xs : List Stage} {t : Stage}
    (st : Stabilizes m a last e) (s : Step a xs e last base t) (ζ : ℂ) :
    ζ^e = 1 ↔ ζ^m = 1 ∧ ∀ n < t.β, a n * ζ^n = a n := by
  constructor
  · intro he
    refine ⟨((st ζ).mp he).1, ?_⟩
    intro n hn
    by_cases h : a n = 0
    · simp [h]
    obtain ⟨j, hj⟩ := s.first n hn h
    rw [hj, pow_mul, he, one_pow, mul_one]
  · rintro ⟨hm,h⟩
    exact (st ζ).mpr ⟨hm, fun n hn => h n (hn.trans_lt s.increasing)⟩

private lemma here {m e last base : ℕ} {a : ℕ → ℂ} {xs : List Stage} {t : Stage}
    (st : Stabilizes m a last e) (s : Step a xs e last base t) :
    Stabilizes m a t.β t.after := by
  intro ζ
  rw [s.next, ← orderOf_dvd_iff_pow_eq_one, Nat.dvd_gcd_iff,
    orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, previous st s ζ]
  constructor
  · rintro ⟨⟨hm,hk⟩,hb⟩
    refine ⟨hm, ?_⟩
    intro n hn
    rcases hn.eq_or_lt with hn | hn
    · rw [hn,hb,mul_one]
    exact hk n hn
  · rintro ⟨hm,hk⟩
    exact ⟨⟨hm, fun n hn => hk n hn.le⟩,
      mul_left_cancel₀ s.support ((hk _ le_rfl).trans (mul_one _).symm)⟩

private lemma measure {m : ℕ} {a : ℕ → ℂ} (hm : 0 < m) (ts : List Stage) :
    ∀ (xs : List Stage) (e last base : ℕ), 0 < e → Chain a xs e last base ts →
      Stabilizes m a last e →
      (∀ z ∈ xs, (changeAt m a z.β).card = z.before - z.after) →
      Measured m a xs ts := by
  induction ts with
  | nil => intros; exact True.intro
  | cons t ts ih =>
    intro xs e last base he hc st old
    have s : Step a xs e last base t := hc.1
    have cur := here st s
    have sets : changeAt m a t.β = nthRootsFinset t.before 1 \ nthRootsFinset t.after 1 := by
      ext ζ
      rw [changeAt, Finset.mem_filter, Finset.mem_sdiff, s.input,
        mem_nthRootsFinset hm, mem_nthRootsFinset he, mem_nthRootsFinset s.lower,
        previous st s ζ, cur ζ]
      constructor
      · rintro ⟨H,A,B⟩
        exact ⟨⟨H,A⟩, fun h => B (h.2 _ le_rfl)⟩
      · rintro ⟨⟨H,A⟩,B⟩
        refine ⟨H,A,fun h => B ⟨H,?_⟩⟩
        intro n hn
        rcases hn.eq_or_lt with hn|hn
        · rw [hn]; exact h
        exact A _ hn
    have sub : nthRootsFinset t.after (1 : ℂ) ⊆ nthRootsFinset t.before 1 := by
      rw [s.input]
      intro ζ hz
      rw [mem_nthRootsFinset s.lower, cur ζ] at hz
      rw [mem_nthRootsFinset he, previous st s]
      exact ⟨hz.1, fun n hn => hz.2 n hn.le⟩
    have count : (changeAt m a t.β).card = t.before - t.after := by
      rw [sets, Finset.card_sdiff_of_subset sub,
        (Complex.isPrimitiveRoot_exp t.before (by rw [s.input]; omega)).card_nthRootsFinset,
        (Complex.isPrimitiveRoot_exp t.after s.lower.ne').card_nthRootsFinset]
    refine ⟨sets,count,?_,?_,ih _ _ _ _ s.lower hc.2 cur ?_⟩
    · intro z hz
      rw [old z hz, s.input]
      exact s.exact z hz
    · rw [s.linking,s.input,earlier]
      congr 2
      apply List.map_congr_left
      intro z hz
      rw [old z hz]
    · intro z hz
      rcases List.mem_append.mp hz with hx | hx
      · exact old z hx
      rw [List.mem_singleton.mp hx]
      exact count

theorem count : Count_Stmt := by
  intro m a ts hm h0 ht
  apply measure hm ts [] m m 1 hm ht.1
  · intro ζ
    exact ⟨fun h => ⟨h, fun n hn => by simp [h0 _ hn]⟩, And.left⟩
  · simp

theorem realized : Realized_Stmt := by
  intro m a y r h
  obtain ⟨ts,hc⟩ := branch m a y r h
  exact ⟨ts,hc,count m a ts h.positive h.order hc⟩

end
end Frontier.RudolphSmoothSheets
