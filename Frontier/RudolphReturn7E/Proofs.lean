module

public import Frontier.RudolphReturn7E.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7E
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphHandles5Cover Frontier.RudolphBookActual Frontier.RudolphBookSum
  Frontier.RudolphDiskExterior Frontier.RudolphFilled Frontier.RudolphCapPage
  Frontier.RudolphMonodromy Frontier.RudolphStride Frontier.RudolphSplit6
  Frontier.RudolphCaps5Band

theorem cap : Cap_Stmt := by
  intro m W A ready sep d e r a tube ha lt side S _ _ i j L Q fit D cap J ext disk s t ns x pagex xs xt
  obtain ⟨g,_,eg,gl⟩ := RudolphHandles5Cover.embed ready tube ha lt L fit cap
  choose f inc ef room using gl
  have outside (y) (py : D.phase y = 1) (moved : ¬ Fix D t y) : ∃ k, y ∈ range (f k) := by
    let v : ↥(page D.phase) := ⟨y,py⟩
    obtain ⟨w,ew⟩ := J.surjective v
    obtain ⟨z,rfl⟩ := Quot.exists_rep w
    cases z with
    | inr z =>
      have one : Turns D 1 v.val := by
        unfold Turns
        rw [← ew,Nat.cast_one,disk]
      exact (moved (multi (one_dvd _) one)).elim
    | inl z =>
      have vy : v.val.val.val = z.val.val := by
        rw [← ew]
        simpa only [D.flow.start,Q.flow.start] using ext z 0
      obtain ⟨⟨k,u⟩,eu⟩|⟨⟨b,c⟩,ev⟩ := (Set.ext_iff.mp L.cover _).mp z.val.property
      · refine ⟨k,u,?_⟩
        rw [ef]
        exact Subtype.ext (Subtype.ext ((eg _).trans (eu.trans vy.symm)))
      apply (moved _).elim
      change D.flow.go (t,v.val) = v.val
      apply Subtype.ext
      apply Subtype.ext
      rw [vy,← ew,ext,(fit.2 _ _ _ ev.symm).2,RudolphCaps5Band.integral,one_mul,ev]
  by_cases iso : ∀ᶠ y in 𝓝 x, D.phase y = 1 → Fix D t y → y = x
  · exact Or.inr iso
  left
  have all (k) : ∀ᶠ y in 𝓝 x, y ∈ range (f k) → Fix D s y → Fix D t y := by
    let _ := isCompact_iff_compactSpace.mp (ready k).1.compact
    have th := patch (inc k) (by decide) (sep k) (W := ∅)
      (fun z hz => ⟨room k z hz,notMem_empty _⟩)
    rcases th s t (by exact_mod_cast ns) x xs xt with v|⟨_,bad⟩
    · exact v
    exact (iso (by rw [pagex] at bad; exact bad)).elim
  filter_upwards [Filter.eventually_all.mpr all] with y hy py ys
  by_contra bad
  obtain ⟨k,hk⟩ := outside y py bad
  exact bad (hy k hk ys)

theorem split : Split_Stmt := by
  intro X _ A D Z h x J R _ s B pf proj ns compact period k t
  let i := fun y : B => (J y.val).val
  have ci : Continuous i := by unfold i; fun_prop
  have inj : Injective i := Subtype.val_injective.comp (J.injective.comp Subtype.val_injective)
  have pagei (y) : D.phase (i y) = 1 := (J y.val).property
  have ret (n : ℕ) (y : B) : R.act n y.val = y.val ↔ Fix D n (i y) := by
    have eq : (J (R.act n y.val)).val = D.flow.go (n,i y) := by
      apply Subtype.ext
      rw [proj,R.above,AddMonoidHom.id_apply,Int.cast_natCast]
      have pi : (⟨Z.proj y.val.val,y.val.property.1⟩ : ↥A) = i y := Subtype.ext (proj _).symm
      rw [pi]
    unfold RudolphReturn7A.Fix
    rw [← eq]
    exact (Subtype.val_injective.comp J.injective).eq_iff.symm
  let F : Set ↥B := {y | R.act ((t*k:ℕ):ℤ) y.val = y.val}
  have cf : IsClosed F := isClosed_eq ((R.act _).continuous.comp continuous_subtype_val) continuous_subtype_val
  have alt (u : B) (hu : u ∈ F) (no : u ∉ interior F) : ∀ᶠ y in 𝓝 u, y ∈ F → y = u := by
    rcases pf s (t*k) ns (i u) (pagei u) ((ret _ u).mp (period _ u.property)) ((ret _ u).mp hu) with a|b
    · apply (no _).elim
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [(ci.continuousAt (x := u)).tendsto.eventually a] with y hy
      exact (ret _ y).mpr (hy (pagei y) ((ret _ y).mp (period _ y.property)))
    filter_upwards [(ci.continuousAt (x := u)).tendsto.eventually b] with y hy fy
    exact inj (hy (pagei _) ((ret _ y).mp fy))
  have cl : IsClosed (interior F) := by
    apply isClosed_iff_frequently.mpr
    intro u freq
    by_contra no
    have fix := isClosed_iff_frequently.mp cf u (freq.mono (fun _ h => interior_subset h))
    obtain ⟨y,hy,eq⟩ := (freq.and_eventually (alt u fix no)).exists
    exact no ((eq (interior_subset hy)) ▸ hy)
  let _ := isCompact_iff_compactSpace.mp compact
  have fin : (F \ interior F).Finite := by
    apply (cf.sdiff isOpen_interior).isCompact.finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro u hu
    obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp (alt u hu.1 hu.2)
    refine ⟨U,op,Set.ext fun y => ⟨fun p => sub p.1 p.2.1,?_⟩⟩
    rintro rfl
    exact ⟨mem,hu⟩
  have iff (y : B) : (R.act (k:ℤ))^[t] y.val = y.val ↔ y ∈ F := by
    rw [iterateAct,nsmul_eq_mul,← Nat.cast_mul]
    rfl
  exact ⟨interior F,⟨cl,isOpen_interior⟩,fun y h => (iff y).mpr (interior_subset h),
    fin.subset (fun y h => ⟨(iff y).mp h.1,h.2⟩)⟩

end Frontier.RudolphReturn7E
end
