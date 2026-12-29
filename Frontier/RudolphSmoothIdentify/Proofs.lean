module

public import Frontier.RudolphSmoothIdentify.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology FormalMultilinearSeries Polynomial
open scoped ContDiff Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets

open Frontier.RudolphSmoothDetour
open Frontier.RudolphSmoothBraids Frontier.RudolphFinish Frontier.RudolphTowers
namespace Frontier.RudolphSmoothIdentify

theorem classify : Classify_Stmt := by
  have possible : ∀ l : List (ℕ × ℕ), ∃ v : Loop, ∀ k, Model k l →
      Knot v ∧ Isotopic k v ∧ (l = [] → Isotopic k standard) := by
    intro l
    by_cases h : ∃ k, Model k l
    · obtain ⟨_,m,a,y,r,ts,ρ,hy,ht,hc,hρ,_⟩ := h
      refine ⟨braid m y ρ, ?_⟩
      rintro k ⟨n,b,w,s,us,σ,hw,hu,hd,hσ,hi⟩
      have e := RudolphSmoothBraids.equal n m b a w y s r us ts hw hy hu ht
        (hd.trans hc.symm) σ ρ hσ hρ
      have hk : Isotopic k (braid m y ρ) := .trans _ _ _ hi e
      refine ⟨(radius m a y r hy).2.1 ρ hρ,hk,?_⟩
      intro he
      have t0 : ts = [] := by simpa [RudolphSmoothDetour.code] using hc.trans he
      have em : m = 1 := ht.2.2.mp t0
      subst m
      exact .trans _ _ _ hk (.rel _ _ (RudolphSmoothBraids.core a y r hy ρ hρ))
    · exact ⟨standard, fun k hk => False.elim (h ⟨k,hk⟩)⟩
  choose build hb using possible
  exact ⟨build,fun k l h => hb l k h⟩

theorem names : Names_Stmt := by
  intro n m N D K idx pos e hs hm
  obtain ⟨build,hb⟩ := classify
  exact ⟨⟨e,hs,build,fun j => (hb _ _ (hm j)).2.1⟩⟩

end Frontier.RudolphSmoothIdentify
end
