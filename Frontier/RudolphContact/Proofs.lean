module

public import Frontier.RudolphContact.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Polynomial

namespace Frontier.RudolphContact

lemma root_subset {m e : ℕ} (me : 0 < m) (ep : 0 < e) (d : e ∣ m) :
    roots e ⊆ roots m := by
  intro ζ z
  have w := (mem_nthRootsFinset ep _).mp z
  apply (mem_nthRootsFinset me _).mpr
  obtain ⟨j,rfl⟩ := d
  rw [pow_mul,w,one_pow]

private def prior (xs : List Stage) :=
  (xs.map fun t => (t.before-t.after)*t.β).sum

private lemma scaling {a : ℕ → ℂ} {xs : List Stage} {e l b : ℕ} {t : Stage}
    (s : Step a xs e l b t) :
    prior xs + e * t.β = e * (t.after * t.q) := by
  rw [s.linking,mul_add,add_comm]
  congr 1
  unfold prior earlier
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v hv
  rw [← mul_assoc,Nat.mul_div_cancel' (s.exact v hv)]

private lemma contacts {m : ℕ} {a : ℕ → ℂ} (mp : 0 < m) (ts : List Stage) :
    ∀ (xs : List Stage) (e l b : ℕ), e ∣ m → Chain a xs e l b ts →
      Measured m a xs ts →
      (∀ ζ ∈ roots m, ζ ∉ roots e → ∃ k ≤ l, First a ζ k) →
      (∀ w : ℂ → ℕ∞, (∀ ζ ∈ roots m, ∀ k ≤ l, First a ζ k → w ζ = k) →
        ∑ ζ ∈ roots m, w ζ = ↑(prior xs) + ∑ ζ ∈ roots e, w ζ) →
      ∀ t ∈ ts, Contact m a t := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    intro xs e l b dvd ch ms older previous
    obtain ⟨s,rest⟩ := ch
    obtain ⟨setEq,cnt,_,_,more⟩ := ms
    rw [s.input] at setEq cnt
    have ep := Nat.pos_of_dvd_of_pos dvd mp
    have next : t.after ∣ e := ⟨_,s.slope.symm⟩
    have sub := root_subset ep s.lower next
    have hit (ζ : ℂ) (z : ζ ∈ roots e \ roots t.after) : ζ ∈ roots m ∧ First a ζ t.β := by
      rw [← show changeAt m a t.β = roots e \ roots t.after from setEq] at z
      exact Finset.mem_filter.mp z
    intro u hu
    rcases List.mem_cons.mp hu with rfl|inTail
    · refine ⟨s.input.symm ▸ ep,s.lower,s.support,s.input.symm ▸ dvd,
        s.slope.trans s.input.symm,?_,?_,?_⟩
      · rw [s.input]
        exact s.first
      · rw [s.input]
        intro ζ z n
        obtain ⟨k,le,h⟩ := older ζ z n
        exact ⟨k,le.trans_lt s.increasing,h⟩
      intro w fixed first
      rw [s.input] at fixed ⊢
      have eq : (∑ ζ ∈ roots e, w ζ) = ↑(e * u.β) := by
        rw [Finset.sum_congr rfl fixed,Finset.sum_const,nsmul_eq_mul,
          show (roots e).card = e from (Complex.isPrimitiveRoot_exp e ep.ne').card_nthRootsFinset,
          Nat.cast_mul]
      rw [previous w (fun ζ z k le => first ζ z k (le.trans_lt s.increasing)),
        eq,← Nat.cast_add,scaling s]
    refine ih _ _ _ _ (next.trans dvd) rest more ?_ ?_ u inTail
    · intro ζ z ne
      by_cases hz : ζ ∈ roots e
      · exact ⟨t.β,le_rfl,(hit _ (Finset.mem_sdiff.mpr ⟨hz,ne⟩)).2⟩
      obtain ⟨k,le,h⟩ := older _ z hz
      exact ⟨k,le.trans s.increasing.le,h⟩
    intro w hw
    have h (ζ : ℂ) (z : ζ ∈ roots e \ roots t.after) : w ζ = t.β :=
      hw _ (hit _ z).1 _ le_rfl (hit _ z).2
    rw [previous w (fun ζ z k le => hw ζ z k (le.trans s.increasing.le)),
      ← Finset.sum_sdiff sub,Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,
      ← show changeAt m a t.β = roots e \ roots t.after from setEq,cnt,
      show prior (xs ++ [t]) = prior xs + (e-t.after)*t.β by simp [prior,s.input],
      Nat.cast_add,Nat.cast_mul,add_assoc]

theorem contact : Contact_Stmt := by
  intro m a ts mp z ht
  refine contacts mp ts [] m m 1 (dvd_refl _) ht.1
    (RudolphSmoothSheets.count m a ts mp z ht) ?_ ?_
  · exact fun _ h n => (n h).elim
  intro w _
  simp [prior]

end Frontier.RudolphContact
end
