module

public import Frontier.RudolphHandle4Tests.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Tests

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphCircle FreeAddCommGroup
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

/-- Split off the endpoints, separately on each path component. -/
theorem closeUp (Y : Type) [TopologicalSpace Y] :
    ∃ s : C₀ Y →+ C₁ Y, ∀ c : C₁ Y, boundary1 (c - s (boundary1 c)) = 0 := by
  let set (x : Y) : Y → Prop := fun y => Joined y x
  have non (x : Y) : ∃ y, set x y := ⟨x,Joined.refl x⟩
  let choose (x : Y) := Classical.choose (non x)
  have start (x) : Joined (choose x) x := Classical.choose_spec (non x)
  have same {x y : Y} (h : Joined x y) : choose x = choose y := by
    have e : set x = set y := funext fun _ => propext ⟨fun u => Joined.trans u h,
      fun u => Joined.trans u h.symm⟩
    have hchoose : ∀ {Q₁ Q₂ : Y → Prop} (h₁ : ∃ z, Q₁ z) (h₂ : ∃ z, Q₂ z), Q₁ = Q₂ →
        Classical.choose h₁ = Classical.choose h₂ := by rintro Q _ _ _ rfl; rfl
    exact hchoose (non x) (non y) e
  let s := lift (fun x => of (start x).somePath.toContinuousMap)
  refine ⟨s,?_⟩
  have aux (c : C₁ Y) : boundary1 (s (boundary1 c)) = boundary1 c := by
    induction c using FreeAddCommGroup.induction_on with
    | zero => simp
    | of e =>
      have path (x : Y) : boundary1 (s (of x)) = of x - of (choose x) := by
        simp only [s,boundary1,lift_apply_of]
        change of ((start x).somePath 1) - of ((start x).somePath 0) = _
        rw [Path.target,Path.source]
      rw [show boundary1 (of e) = of (e 1) - of (e 0) from lift_apply_of _ _,
        map_sub,map_sub,path,path,same (show Joined (e 0) (e 1) from ⟨raw e⟩)]
      abel
    | neg _ ih => rw [map_neg,map_neg,map_neg,ih]
    | add _ _ ih ij => rw [map_add,map_add,map_add,ih,ij]
  intro c
  rw [map_sub,aux,sub_self]

theorem generated_zero (z : closed k Y) {s : Set (C₁ Y)} (h : ∀ c ∈ s, lift z.val c = 0) :
    generated s ≤ (lift z.val).ker := by
  refine sup_le ((AddSubgroup.closure_le _).mpr (fun c hc => AddMonoidHom.mem_ker.mpr (h c hc))) ?_
  rintro _ ⟨w,rfl⟩
  exact boundary z w

theorem exact_iff (r : Ranges P B) (z : closed k Y) :
    z ∈ exacts k Y ↔ ∀ x, lift z.val (picked B x) = 0 := by
  constructor
  · rintro ⟨v,hv⟩ x
    have he : lift z.val = (lift v).comp boundary1 := by
      ext e
      simp only [AddMonoidHom.comp_apply, boundary1, lift_apply_of, map_sub,hv]
    rw [he,AddMonoidHom.comp_apply,picked,(cycles _).2,map_zero]
  intro h
  obtain ⟨s,hs⟩ := closeUp Y
  have low := generated_zero z (s := Set.range (picked B)) (by rintro _ ⟨x,rfl⟩; exact h x)
  refine ⟨fun y => lift z.val (s (of y)),?_⟩
  intro e
  have eq := AddMonoidHom.mem_ker.mp (low (r.span _ (hs (of e))))
  rw [map_sub,lift_apply_of,sub_eq_zero,show boundary1 (of e) = of (e 1) - of (e 0) from
    lift_apply_of _ _,map_sub,map_sub] at eq
  exact eq

def mix {α V : Type} [Fintype α] [AddCommGroup V] (v : α → V) : (α → ℤ) →+ V :=
  AddMonoidHom.mk' (fun a => ∑ x, a x • v x) (by
    intro a b
    simp only [Pi.add_apply,add_zsmul,Finset.sum_add_distrib])

theorem basisEntry {α V : Type} [Fintype α] [DecidableEq α] [AddCommGroup V] (v : α → V) (x : α) :
    mix v (fun y => if y = x then 1 else 0) = v x := by
  change ∑ y, (if y = x then (1:ℤ) else 0) • v y = _
  simp [ite_smul]

theorem combine (r : Ranges P B) (c : C₁ Y) (hc : boundary1 c = 0) :
    ∃ a : Crop D → ℤ, ∃ w, boundary2 w = c - mix (picked B) a := by
  obtain ⟨b,hb,_,⟨w,rfl⟩,eq⟩ := AddSubgroup.mem_sup.mp (r.span c hc)
  have low : AddSubgroup.closure (Set.range (picked B)) ≤ (mix (picked B)).range := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,basisEntry _ x⟩
  obtain ⟨a,rfl⟩ := low hb
  exact ⟨a,w,by rw [← eq,add_sub_cancel_left]⟩

theorem coordinates (r : Ranges P B) (ind : Independent B) :
    ∃ φ : C₁ Y →+ (Crop D → ℤ), (∀ w, φ (boundary2 w) = 0) ∧
      ∀ x, φ (picked B x) = (fun y => if y = x then 1 else 0) := by
  obtain ⟨s,hs⟩ := closeUp Y
  let cl : C₁ Y →+ C₁ Y := AddMonoidHom.id _ - s.comp boundary1
  let m := mix (picked B)
  choose a w ha using (fun c => combine r _ (hs c))
  have h (c) : boundary2 (w c) = cl c - m (a c) := ha c
  have unique (c) (b : Crop D → ℤ) (u) (e : boundary2 u = cl c - m b) : a c = b := by
    have hu : boundary2 (u - w c) = m (a c - b) := by rw [map_sub,e,h,map_sub];abel
    exact sub_eq_zero.mp (funext (ind _ _ hu))
  have add (c d) : a (c+d) = a c + a d := by
    apply unique _ _ (w c+w d)
    rw [map_add,h,h,map_add,map_add]
    abel
  refine ⟨AddMonoidHom.mk' a add,?_,?_⟩
  · intro u
    apply unique _ _ u
    simp [cl,RudolphCircle.zero₁]
  intro x
  apply unique _ _ 0
  rw [map_zero,eq_sub_iff_add_eq,zero_add]
  refine (basisEntry (picked B) x).trans ?_
  simp only [cl,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
    picked,(cycles _).2,map_zero,sub_zero]

theorem from_integral (r : Ranges P B) (ind : Independent B) (v : Crop D → k) :
    ∃ z : closed k Y, ∀ x, lift z.val (picked B x) = v x := by
  obtain ⟨φ,hw,h⟩ := coordinates r ind
  let g := (mix v).comp φ
  let z : closed k Y := ⟨fun e => g (of e),by
    intro t
    have ht : g (boundary2 (of t)) = 0 := by rw [AddMonoidHom.comp_apply,hw,map_zero]
    simp only [boundary2,lift_apply_of,map_sub,map_add,sub_eq_zero] at ht
    exact ht⟩
  refine ⟨z,?_⟩
  have eq : lift z.val = g := by
    ext e
    rw [lift_apply_of]
  intro x
  rw [eq,AddMonoidHom.comp_apply,h]
  exact basisEntry v x

theorem from_rank (r : Ranges P B) (low : Fintype.card (Crop D) ≤ Module.finrank k (H1 k Y))
    (v : Crop D → k) : ∃ z : closed k Y, ∀ x, lift z.val (picked B x) = v x := by
  let L : closed k Y →ₗ[k] (Crop D → k) := {
    toFun := fun z x => lift z.val (picked B x)
    map_add' := by
      intro z w
      funext x
      change readCell _ (z+w) _ = readCell _ z _ + readCell _ w _
      simp only [RudolphHandle4Cycles.read,Submodule.coe_add,Pi.add_apply]
      abel
    map_smul' := by
      intro a z
      funext x
      change readCell _ (a • z) _ = a • readCell _ z _
      simp only [RudolphHandle4Cycles.read,Submodule.coe_smul,Pi.smul_apply,smul_sub] }
  have eq : exacts k Y = L.ker := by
    ext z
    rw [LinearMap.mem_ker,exact_iff r]
    exact funext_iff.symm
  let Q := (exacts k Y).liftQ L eq.le
  have inj : Function.Injective Q :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ eq.ge)
  let _ := FiniteDimensional.of_injective _ inj
  have lo : Module.finrank k (Crop D → k) ≤ Module.finrank k (H1 k Y) := by
    rw [Module.finrank_pi]
    exact low
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) lo) (f := Q)).mp inj
  obtain ⟨z,hz⟩ := onto v
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨w,congrFun hz⟩

theorem extend_board (num : Numeric D S) (r : Ranges P B) (z : closed k Y) (l : Fin N)
    (g : ℕ → ℕ → ℕ → k) (hg : Balanced (D.copies l) (D.p l) (D.q l) g)
    (he : ∀ x : Box (D.copies l) (D.p l - 1) (D.q l - 1),
      lift z.val (picked B ⟨l,x⟩) = g x.1 x.2.1 x.2.2)
    (j : ℕ) (hj : j < period D l) :
    ∃ x : Box (D.copies l) (D.p l) (D.q l), (index _ _ _ x).val = j ∧
      readCell (B l) z j = g x.1 x.2.1 x.2.2 := by
  obtain ⟨x,hx⟩ := (bij (num.coprime l)).2 (⟨j,hj⟩ : Fin (D.copies l*(D.p l*D.q l)))
  have eq := congrArg Fin.val hx
  obtain ⟨hb,inside⟩ := balance (B l) z (r.caps l)
  refine ⟨x,eq,?_⟩
  change (index _ _ _ x).val = j at eq
  rw [← eq,inside]
  exact (RudolphHandle4Grid.complete (num.size l).1 (num.size l).2).2 _ g hb hg he x

theorem test : Test_Stmt := by
  intro Y _ N S D f P B num nz r k _ rank
  choose a ha using fun i => loop (B i) (r.access i).somePath
  choose l hl using ha
  have low (z : closed k Y) (i : Fin N)
      (zero : ∀ t : Fin P.g × Bool, P.node t.1 = i → z.val (P.edge t).toContinuousMap = 0)
      (x : Box (D.copies i) (D.p i - 1) (D.q i - 1)) :
      lift z.val (picked B ⟨i,x⟩) = 0 := by
    refine AddMonoidHom.mem_ker.mp (generated_zero z ?_ (r.inside ⟨i,x⟩))
    rintro _ ⟨t,ht,rfl⟩
    rw [lift_apply_of]
    exact zero t ht
  refine ⟨⟨r.bound.trans_eq (RudolphHandle4Grid.size num nz),?_,l,?_,?_,?_⟩,
    fun z i j => ((hl i).2.2 z j).1⟩
  · intro z h
    exact (exact_iff r z).mpr (fun x => low z x.1 (fun t _ => h t) x.2)
  · intro i z
    have eq := ((hl i).2.2 z 0).2
    rw [zero_add] at eq
    rw [((hl i).2.2 z _).1,period,eq,← ((hl i).2.2 z 0).1]
    rfl
  · intro i z h j hj
    rw [((hl i).2.2 z j).1]
    obtain ⟨_,_,e⟩ := extend_board num r z i (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced]) (low z i h) j hj
    exact e
  intro i
  let v := fun x : Crop D => if i = x.1 then tile k x.2.1 x.2.2.1 x.2.2.2 else 0
  obtain ⟨z,hz⟩ := rank.elim (fun h => from_rank r h v) (fun h => from_integral r h v)
  refine ⟨z,?_⟩
  intro m j hj
  rw [((hl m).2.2 z j).1]
  by_cases eq : i = m
  · subst m
    obtain ⟨x,hx,ex⟩ := extend_board num r z i (tile k)
      (RudolphHandle4Grid.complete (num.size i).1 (num.size i).2).1
      (fun x => by rw [hz];simp [v]) j hj
    rw [ite_eq_left rfl,ex,← hx]
    exact ((RudolphHandle4Grid.identify (num.coprime i)).2 (num.level i) (num.size i).1
      (num.size i).2 k x).symm
  rw [ite_eq_right eq]
  obtain ⟨_,_,e⟩ := extend_board num r z m (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced])
    (fun x => by rw [hz];simp [v,eq]) j hj
  exact e

theorem actual : Actual_Stmt := by
  intro u m K idx pos G X _ A D H Z h x J hj R
  choose B hb using RudolphHandle4Bridge.actual G H J hj R
  exact ⟨B,hb,fun _ r => test (G.label.numeric G.D.block) G.nz r⟩

end Frontier.RudolphHandle4Tests
end
