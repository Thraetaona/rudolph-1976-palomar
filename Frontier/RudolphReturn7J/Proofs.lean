module

public import Frontier.RudolphReturn7J.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7J
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphReturn7F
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
  by_cases iso : Zoom D t x
  · exact Or.inr iso
  left
  have all (k) : ∀ᶠ y in 𝓝 x, y ∈ range (f k) → Fix D s y → Fix D t y := by
    let _ := isCompact_iff_compactSpace.mp (ready k).1.compact
    have th := RudolphReturn7F.patch (inc k) (by decide) (sep k) (W := ∅)
      (fun z hz => ⟨room k z hz,notMem_empty _⟩)
    rcases th s t (by exact_mod_cast ns) x xs xt with v|⟨_,bad⟩
    · exact v
    exact (iso bad).elim
  filter_upwards [Filter.eventually_all.mpr all] with y hy py ys
  by_contra bad
  obtain ⟨k,hk⟩ := outside y py bad
  exact bad (hy k hk ys)


theorem forget : Forget_Stmt := by
  intro X _ D h s t hs x px xs xt
  rcases h s t hs x px xs xt with reg|⟨u,v,S,_,z,nv,m,i,e⟩
  · exact Or.inl reg
  right
  filter_upwards [m,e] with y hy eq py fix
  rw [show D.flow.go (t,y) = y from fix] at eq
  have yz : u y = 0 := by
    by_contra nz
    exact nv (Circle.ext (by
      rw [Circle.coe_one]
      exact mul_right_cancel₀ nz (eq.symm.trans (one_mul _).symm)))
  exact i ⟨hy,py.trans px.symm⟩ ⟨mem_of_mem_nhds m,rfl⟩ (yz.trans z.symm)

theorem polar : Polar_Stmt := by
  intro X _ A D Z h x J R s B pf proj ns period k a ha fix
  let i := fun y => (J y).val
  have ci : Continuous i := by unfold i; fun_prop
  have inj : Injective i := Subtype.val_injective.comp J.injective
  have pagei (y) : D.phase (i y) = 1 := (J y).property
  have eq (n : ℕ) (y) : i (R.act n y) = D.flow.go (n,i y) := by
    apply Subtype.ext
    unfold i
    rw [proj,R.above,AddMonoidHom.id_apply,Int.cast_natCast]
    have pi : (⟨Z.proj y.val,y.property.1⟩ : ↥A) = (J y).val := Subtype.ext (proj _).symm
    rw [pi]
  have ret (n : ℕ) (y) : R.act n y = y ↔ Fix D n (i y) := by
    unfold RudolphReturn7A.Fix
    rw [← eq,inj.eq_iff]
  rcases pf s k ns _ (pagei a) ((ret _ _).mp (period _ ha)) ((ret _ _).mp fix) with reg|iso
  · left
    filter_upwards [(ci.continuousAt (x := a)).tendsto.eventually reg] with y hy ys
    exact (ret _ y).mpr (hy (pagei _) ((ret _ y).mp (period _ ys)))
  right
  obtain ⟨u,v,S,cu,z,nv,m,j,rot⟩ := iso
  refine ⟨u ∘ i,v,i ⁻¹' S,cu.comp ci.continuousAt,z,nv,ci.continuousAt m,?_,?_⟩
  · intro y hy b hb e
    exact inj (j ⟨hy,(pagei y).trans (pagei a).symm⟩ ⟨hb,(pagei b).trans (pagei a).symm⟩ e)
  filter_upwards [(ci.continuousAt (x := a)).tendsto.eventually rot] with y hy
  simp only [comp_apply,eq,hy]

end Frontier.RudolphReturn7J
end
