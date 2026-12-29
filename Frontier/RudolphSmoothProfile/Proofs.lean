module

public import Frontier.RudolphSmoothProfile.Statements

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
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace

namespace Frontier.RudolphSmoothProfile

private lemma bounds {a : ℕ → ℂ} {xs ts : List Stage} {e last base : ℕ}
    (h : Chain a xs e last base ts) :
    ∀ w ∈ spine ts, w.1 < e := by
  induction ts generalizing xs e last base with
  | nil => simp [spine]
  | cons t ts ih =>
    rw [Chain] at h
    obtain ⟨s,c⟩ := h
    intro w hw
    rw [show spine (t::ts) = insert (row t) (spine ts) by simp [spine]] at hw
    rcases Finset.mem_insert.mp hw with rfl|v
    · exact s.drops
    exact (ih c w v).trans s.drops

private lemma shape {a : ℕ → ℂ} {xs ts : List Stage} {e last base : ℕ}
    (h : Chain a xs e last base ts) (hne : ts ≠ []) : Levels (spine ts) := by
  induction ts generalizing xs e last base with
  | nil => contradiction
  | cons t ts ih =>
    rw [Chain] at h
    obtain ⟨s,c⟩ := h
    have peel (u : Stage) (us : List Stage) :
        spine (u::us) = insert (row u) (spine us) := by simp [spine]
    rw [peel]
    have lt := bounds c
    have rec' (n : ts ≠ []) := ih c n
    constructor
    · by_cases empty : ts = []
      · subst ts
        exact ⟨_,Finset.mem_insert_self _ _,c⟩
      obtain ⟨w,hw,eq⟩ := (rec' empty).outside
      exact ⟨w,Finset.mem_insert_of_mem hw,eq⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl|q
      · exact ⟨s.lower,s.positive.1,s.positive.2,s.primitive⟩
      exact (rec' (by rintro rfl; simp [spine] at q)).size w q
    · intro u hu v hv eq
      rcases Finset.mem_insert.mp hu with rfl|p <;> rcases Finset.mem_insert.mp hv with rfl|q
      · rfl
      · exact ((lt _ q).ne eq.symm).elim
      · exact ((lt _ p).ne eq).elim
      exact (rec' (by rintro rfl; simp [spine] at p)).unique _ p _ q eq
    · intro u hu ne
      rcases Finset.mem_insert.mp hu with rfl|p
      · cases ts with
        | nil => exact (ne c).elim
        | cons v vs =>
          rw [Chain] at c
          obtain ⟨sv,cv⟩ := c
          refine ⟨row v,Finset.mem_insert_of_mem (by rw [peel]; exact Finset.mem_insert_self _ _),
            sv.slope.symm,sv.growth,?_⟩
          intro w hw small
          rcases Finset.mem_insert.mp hw with rfl|mem
          · exact (lt_irrefl _ small).elim
          rw [peel] at mem
          rcases Finset.mem_insert.mp mem with rfl|q
          · exact le_rfl
          exact (bounds cv _ q).le
      obtain ⟨v,hv,eq,g,b⟩ := (rec' (by rintro rfl; simp [spine] at p)).next u p ne
      refine ⟨v,Finset.mem_insert_of_mem hv,eq,g,?_⟩
      intro w hw small
      rcases Finset.mem_insert.mp hw with rfl|q
      · exact (not_lt_of_ge (lt _ p).le small).elim
      exact b w q small

private lemma decreasing {a : ℕ → ℂ} {xs ts : List Stage} {e last base : ℕ}
    (h : Chain a xs e last base ts) : ts.Pairwise (fun t u => u.after < t.after) := by
  induction ts generalizing xs e last base with
  | nil => exact .nil
  | cons t ts ih =>
    rw [Chain] at h
    exact List.pairwise_cons.mpr ⟨fun u hu => bounds h.2 (row u)
      (List.mem_toFinset.mpr (List.mem_map_of_mem hu)),ih h.2⟩

theorem ordered : Profile_Stmt := by
  intro m a ts h ne
  refine ⟨shape h.1 ne,?_⟩
  let E := fun z : Row => toLex (z.1,toLex z.2)
  let list := (ts.map (E ∘ row)).reverse
  have mono : list.Pairwise (· < ·) := by
    rw [show list = _ from rfl,List.pairwise_reverse,List.pairwise_map]
    exact (decreasing h.1).imp fun {_ _} v => Prod.Lex.lt_iff.mpr (.inl v)
  have image : (spine ts).image E = list.toFinset := by
    ext z
    simp [spine,list,Function.comp_def]
  unfold instructions
  rw [image,(List.toFinset_sort _ mono.nodup).mpr (mono.imp fun t => t.le)]
  simp [list,E,row,RudolphSmoothDetour.code,Function.comp_def]

theorem representative : Braid_Stmt := by
  intro k h ne
  obtain ⟨m,a,y,r,ts,ha,ht,hm,md,v⟩ := RudolphSmoothPuiseux.algebraic k h
  obtain ⟨sm,kn,_⟩ := RudolphSmoothBraids.radius m a y r ha
  refine ⟨⟨m,a,y,r,ts,ha,ht,hm,(v ne).1,md,sm,?_⟩⟩
  intro ρ good
  obtain ⟨p,b,w,s,us,σ,hb,hu,eq,g,t⟩ := md
  have i : Isotopic k (RudolphSmoothBraids.braid m y ρ) :=
    .trans _ _ _ t (RudolphSmoothBraids.equal p m b a w y s r us ts hb ha hu ht eq σ ρ g good)
  exact ⟨kn ρ good,i,inverse_laws.2.1 _ (kn ρ good),inverse_laws.2.2.2 _ _ i⟩

end Frontier.RudolphSmoothProfile
end
