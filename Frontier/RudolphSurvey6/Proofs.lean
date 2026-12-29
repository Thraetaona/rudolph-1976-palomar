module

public import Frontier.RudolphSurvey6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphSurvey6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6
variable {Z : Type} [TopologicalSpace Z]

theorem sep : Separation_Stmt := by
  intro Z B _ _ γ
  constructor
  rintro ⟨x|⟨k,z⟩⟩
  · change IsClosed {base γ x}
    rw [← image_singleton]
    exact (closes γ).isClosedMap _ isClosed_singleton
  change IsClosed {disk γ k z}
  rw [isClosed_coinduced,isClosed_sum_iff,isClosed_sigma_iff]
  constructor
  · apply Set.Subsingleton.isClosed
    intro x hx
    exact False.elim (Sum.inl_ne_inr (congrArg Space.val
      (show base γ x = disk γ k z from hx)))
  intro i
  apply Set.Subsingleton.isClosed
  have unique (x : Disc) (h : fill γ i x = disk γ k z) : x.val = z.val := by
    unfold fill at h
    split at h
    · exact congrArg Subtype.val (inject h).2
    exact False.elim (Sum.inl_ne_inr (congrArg Space.val h))
  intro x hx y hy
  exact Subtype.ext ((unique x hx).trans (unique y hy).symm)

theorem around {w : Z ≃ₜ Z} {x y : Z} (inv : Joined x (w x)) (h : Joined x y) :
    Joined y (w y) := h.symm.trans (inv.trans (h.map w.continuous))

theorem pcEq {x y : Z} (h : Joined x y) : pathComponent x = pathComponent y := by
  ext z
  exact ⟨fun e => h.symm.trans e,fun e => h.trans e⟩

theorem index : Index_Stmt := by
  intro Z _ w fin
  let A := pathComponent '' exceptional w
  let _ : Fintype A := (fin.image pathComponent).fintype
  let e := (Fintype.equivFin A).symm
  have pick (i : Fin (Fintype.card A)) : ∃ x ∈ exceptional w, pathComponent x = (e i).val :=
    (e i).property
  choose root he hr using pick
  refine ⟨⟨_,root,fun i => (he i).1,?_,?_⟩⟩
  · intro i j eq
    exact e.injective (Subtype.ext ((hr i).symm.trans ((pcEq eq).trans (hr j))))
  intro x hx
  obtain ⟨i,hi⟩ := e.surjective ⟨pathComponent x,mem_image_of_mem _ hx⟩
  refine ⟨i,?_⟩
  change x ∈ pathComponent (root i)
  rw [hr,hi]
  exact Joined.refl x

def turns (w : Z ≃ₜ Z) (x : Z) := Set.range (fun n : ℕ => w^[n] x)

theorem inTurns (w : Z ≃ₜ Z) (x : Z) : x ∈ turns w x := ⟨0,rfl⟩

theorem next {w : Z ≃ₜ Z} {x y z : Z} (h : y ∈ turns w x) (e : z ∈ turns w y) : z ∈ turns w x := by
  obtain ⟨n,rfl⟩ := h
  obtain ⟨m,rfl⟩ := e
  exact ⟨m+n,iterate_add_apply _ _ _ _⟩

theorem places : Places_Stmt := by
  intro Z _ _ w m pos per fin x inv move
  have rev {x y} (h : y ∈ turns w x) : x ∈ turns w y := by
    obtain ⟨j,rfl⟩ := h
    refine ⟨m - j%m,?_⟩
    have u : IsPeriodicPt w m x := per x
    change w^[m-j%m] (w^[j] x) = x
    rw [← u.iterate_mod_apply j,← iterate_add_apply,
      Nat.sub_add_cancel (Nat.mod_lt _ pos).le,per]
  have eq {x y} (h : y ∈ turns w x) : turns w x = turns w y :=
    le_antisymm (fun _ e => next (rev h) e) (fun _ e => next h e)
  have big : (pathComponent x).Infinite := by
    intro small
    let _ := small.isDiscrete.to_subtype
    let _ : PathConnectedSpace (pathComponent x) :=
      isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    have sub : (Set.univ : Set (pathComponent x)).Subsingleton :=
      isPreconnected_univ.subsingleton
    obtain ⟨y,h,ne⟩ := move
    exact ne (congrArg Subtype.val (sub (show (⟨w y,inv.trans (h.map w.continuous)⟩ :
      pathComponent x) ∈ Set.univ from trivial)
      (show (⟨y,h⟩ : pathComponent x) ∈ Set.univ from trivial)))
  have few : (turns w x).Finite := by
    apply (Set.finite_range (fun i : Fin m => w^[i.val] x)).subset
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j%m,Nat.mod_lt _ pos⟩,(show IsPeriodicPt w m x from per x).iterate_mod_apply j⟩
  obtain ⟨y,hy,avoid⟩ := big.exists_notMem_finite (fin.union few)
  change Joined x y at hy
  have reg : RegularAt w y := by
    by_contra h
    exact avoid (.inl ⟨around inv hy,h⟩)
  let N := minimalPeriod w y
  have clk : Clock w x N := by
    intro t
    exact ⟨fun a => (show IsPeriodicPt w t y from a _ hy).minimalPeriod_dvd,
      fun d z h => reg t (isPeriodicPt_iff_minimalPeriod_dvd.mpr d) z (hy.symm.trans h)⟩
  have hn : 1 < N := by
    have hp : 0 < N := IsPeriodicPt.minimalPeriod_pos pos (show IsPeriodicPt w m y from per y)
    by_contra! h
    obtain ⟨z,hz,ne⟩ := move
    exact ne ((clk 1).mpr (by have : N = 1 := by omega
                              rw [this]) _ hz)
  let S := insert x (insert y (exceptional w ∩ pathComponent x))
  have sf : S.Finite := ((fin.inter_of_left _).insert y).insert x
  let A := turns w '' S
  let _ : Fintype A := (sf.image (turns w)).fintype
  let e := (Fintype.equivFin A).symm
  have pick (i : Fin (Fintype.card A)) : ∃ z ∈ S, turns w z = (e i).val := (e i).property
  choose point mem hr using pick
  refine ⟨⟨N,hn,clk,_,?_,point,?_,?_,?_⟩⟩
  · apply Fintype.one_lt_card_iff.mpr
    refine ⟨⟨turns w x,mem_image_of_mem _ (show x ∈ S by simp [S])⟩,
      ⟨turns w y,mem_image_of_mem _ (show y ∈ S by simp [S])⟩,fun h => ?_⟩
    have a : turns w x = turns w y := congrArg Subtype.val h
    exact avoid (.inr (a.symm ▸ inTurns w y))
  · intro i
    rcases mem i with h|h|h
    · rw [h]
    · rw [h];exact hy
    exact h.2
  · intro i j k hk
    exact e.injective (Subtype.ext ((hr i).symm.trans
      ((eq (show point j ∈ turns w (point i) from ⟨k,hk⟩)).trans (hr j))))
  intro z hz nonreg
  have h : z ∈ S := .inr (.inr ⟨⟨around inv hz,nonreg⟩,hz⟩)
  obtain ⟨i,hi⟩ := e.surjective ⟨turns w z,mem_image_of_mem _ h⟩
  refine ⟨i,?_⟩
  change z ∈ turns w (point i)
  rw [hr,hi]
  exact inTurns w z

end Frontier.RudolphSurvey6
end
