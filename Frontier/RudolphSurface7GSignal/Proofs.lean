module

public import Frontier.RudolphSurface7GSignal.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7GSignal
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7FProbe Frontier.RudolphSurface6CPaths 
  Frontier.RudolphPageH1 Frontier.RudolphHandles5Turn FreeAddCommGroup
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem catVal {i j l : Y} (w : closed k Y) (a : Path i j) (b : Path j l) :
    w.val (a.trans b).toContinuousMap = w.val a.toContinuousMap + w.val b.toContinuousMap := by
  obtain ⟨d,r,s,t⟩ := (fill a b (a.trans b)).mp (.refl _)
  rw [← r,← s,← t]
  exact (w.property d).symm

theorem signal : Signal_Stmt := by
  intro Y _ y a F k _
  obtain ⟨l,meas,all⟩ := RudolphHandles5Turn.turn F
  obtain ⟨z,ez⟩ := all k inferInstance
  obtain ⟨u,hu⟩ := periods y z
  refine ⟨z,u,hu,?_⟩
  rintro p q f S E ⟨_,_,v,_,ends⟩ g b c hc d eq
  have h (w : Edge Y) : u (label a w) = z.val (a (w 0)).toContinuousMap +
      z.val w + z.val (a (w 1)).symm.toContinuousMap := by
    rw [label,hu,catVal,catVal]
    rfl
  have cl : boundary1 (of (E b c) - of (E 0 c)) = 0 := by
    rw [map_sub,boundary1,lift_apply_of,lift_apply_of,(ends b c).1,(ends b c).2,(ends 0 c).1,(ends 0 c).2,sub_self]
  rw [meas _ cl] at eq
  have e : l (of (E b c) - of (E 0 c)) = d := by
    exact_mod_cast (mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) eq)
  rw [← e,← ez,map_sub,lift_apply_of,lift_apply_of]
  simp only [glyph,RudolphSurface7DCollect.move,change,Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt (show c < q by omega),rowSucc,map_sub,map_add]
  have a0 := congrArg (fun t => z.val (a t).toContinuousMap) ((ends b c).1.trans (ends 0 c).1.symm)
  have a1 := congrArg (fun t => z.val (a t).symm.toContinuousMap) ((ends b c).2.trans (ends 0 c).2.symm)
  simp only [labels,h]
  rw [a0,a1]
  abel

theorem onGrid {i : Fin N} {C : Cut B i R} {c : Fin (B.copies i)}
    {f : C(ℝ,Slice Z A h)} {S : Set (Slice Z A h)} {E}
    (hp : 0 < B.p i) (hq : 0 < B.q i) (cop : (B.p i).Coprime (B.q i))
    (cir : Circuit J C c f) (gr : Grid (B.p i) (B.q i) f S E) :
    ∃ v, cis v = C.family.slots.label c ∧
      ∀ b u, b < B.p i → u < B.q i → ∀ t : I,
        InChart J C (E b u t) (RudolphSurface7AGrid.point (B.p i) (B.q i) v b u t) := by
  obtain ⟨v,ev,st⟩ := cir
  refine ⟨v,ev,?_⟩
  intro b u hb hu t
  let j := Nat.chineseRemainder cop b u
  have pb : j.val%B.p i = b := Eq.trans j.property.1 (Nat.mod_eq_of_lt hb)
  have qu : j.val%B.q i = u := Eq.trans j.property.2 (Nat.mod_eq_of_lt hu)
  have h := st j t
  rw [indexing hp hq,gr.1,pb,qu] at h
  exact h

theorem powerDir (hp : 0 < p) (hq : 0 < q) (v : ℝ) (b c : ℕ) (t : I) :
    direction (value p q (RudolphSurface7AGrid.point p q v b c t)) = cis v := by
  obtain ⟨val,_,act⟩ := layerPoint hp hq b c t
  rw [← act v,spin_value hp hq,val,mul_one]
  exact Circle.ext (by rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one])

set_option maxHeartbeats 3600000 in
theorem place : Place_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V st f E cir grid i a C
  have num : RudolphZRoots.Numeric G.D G.S := G.label.numeric G.D.block
  have hp (i) := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq (i) := (hp i).trans (num.size i).2
  choose v phase tr using fun j d => onGrid (hp j) (hq j) (num.coprime j) (cir j d) (grid j d)
  obtain ⟨_,placed⟩ := st.1
  obtain ⟨⟨P,pat,inj,u,ph,_,_⟩,cl,_,_⟩ := placed i
  have eqDir (d : Fin (G.D.copies i)) (b c : ℕ) (hb : b < G.D.p i) (hc : c < G.D.q i)
      (t : I) :
      ∃ w, (J (E i d b c t)).val = (V i).family.place w ∧ P.phase w = (V i).family.slots.label d := by
    obtain ⟨w,hw,ew⟩ := tr i d b c hb hc t
    exact ⟨w,ew,by rw [pat.phase,hw,powerDir (hp i) (hq i),phase]⟩
  have vv : cis (v i a) ^ G.D.copies i = u⁻¹ := by
    obtain ⟨w,hw,pw⟩ := eqDir a 0 0 (hp i) (hq i) 0
    have pg := (J (E i a 0 0 0)).property
    change D.phase (J _).val = 1 at pg
    rw [hw,ph,pw,← phase] at pg
    exact eq_inv_of_mul_eq_one_right pg
  obtain ⟨ι,injι,op,law⟩ := layerMap (num.level i) (hp i) (hq i) pat inj cl ph J (v i a) vv
  have hit (b c : ℕ) (hb : b < G.D.p i) (hc : c < G.D.q i) (t : I) :
      ∃ w, w.val.val = RudolphSurface7AGrid.point (G.D.p i) (G.D.q i) 0 b c t ∧ ι w = E i a b c t := by
    obtain ⟨val,sm,act⟩ := layerPoint (hp i) (hq i) b c t
    let y := RudolphSurface7AGrid.point (G.D.p i) (G.D.q i) 0 b c t
    have mem : y ∈ shell (G.D.p i) (G.D.q i) := by
      refine ⟨sm.trans (by norm_num),?_⟩
      change 1/4 ≤ ‖value (G.D.p i) (G.D.q i) y‖
      unfold y;rw [val,norm_one];norm_num
    let w : layer (G.D.p i) (G.D.q i) := ⟨⟨y,mem⟩,by
      change direction (value _ _ y) = 1
      unfold y;rw [val]
      exact Circle.ext (by rw [direction_val one_ne_zero,norm_one,ofReal_one,div_one,Circle.coe_one])⟩
    obtain ⟨s,hs,es,_⟩ := law w
    exact ⟨w,rfl,RudolphSurface7AGrid.unique ⟨s,hs.trans (act (v i a)),es⟩ (tr i a b c hb hc t)⟩
  have miss (j : Fin G.N) (d : Fin (G.D.copies j)) (ne : (j,d.val) ≠ (i,a.val))
      (b c : ℕ) (hb : b < G.D.p j) (hc : c < G.D.q j) (t : I) :
      E j d b c t ∉ range ι := by
    rintro ⟨w,hw⟩
    obtain ⟨r,_,er,pr⟩ := law w
    rw [hw] at er
    by_cases e : j = i
    · subst j
      obtain ⟨s,es,ps⟩ := eqDir d b c hb hc t
      have re := inj (es.symm.trans er)
      have eq := (V i).family.slots.injective (ps.symm.trans
        ((congrArg P.phase re).trans (pr.trans (phase i a))))
      exact ne (by rw [eq])
    exact Set.disjoint_left.mp ((RudolphCaps5Cuts.disjoint st.1).1 j i e)
      ((grid j d).2.1 b c t) ⟨r,er.symm⟩
  obtain ⟨F,rims,read⟩ := RudolphSurface7FProbe.probe (num.size i).1 (num.size i).2 (num.coprime i) C
  let _ := J.symm.t2Space
  let _ := RudolphHandles5Rank.compact (G.D.p i) (G.D.q i)
  obtain ⟨W,on,off⟩ := RudolphHandles5Rank.extend ι injι F (fun z h => rims z (by_contra fun w => h (op z w)))
  have real (b c : ℕ) (hb : b < G.D.p i) (hc : c+1 < G.D.q i) :
      turnRead W (of (E i a b c)) =
        (if c = C.val then (RudolphSurface7FProbe.level (G.D.p i) b:ℝ) else 0) * (2*Real.pi) := by
    obtain ⟨U,hU,eq⟩ := read b c hb hc
    rw [← hU]
    apply turn_arc
    intro t
    obtain ⟨w,hw,ew⟩ := hit b c hb (by omega) t
    rw [← ew,on,eq _ _ hw]
  refine ⟨W,?_⟩
  intro j d b c hb hc
  rw [map_sub]
  by_cases e : (j,d.val) = (i,a.val)
  · rw [ite_eq_left e]
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    obtain rfl := Fin.ext eq
    rw [real _ _ hb hc,real _ _ (hp _) hc,← sub_mul]
    have pos := (num.size j).1
    have nz : (0:ℕ) ≠ G.D.p j-1 := by omega
    by_cases cc : c = C.val <;> by_cases bb : b = G.D.p j-1 <;>
      simp [RudolphSurface7FProbe.level,delta,cc,bb,nz]
  have zero (l : ℕ) (hl : l < G.D.p j) : turnRead W (of (E j d l c)) = 0 := by
    rw [turn_arc _ _ (ContinuousMap.const I 0)
      (fun t => (off _ (miss j d e l c hl (by omega) t)).trans cis_zero.symm)]
    simp
  rw [zero b hb,zero 0 (hp j),ite_eq_right e,sub_zero,Int.cast_zero,zero_mul]

end Frontier.RudolphSurface7GSignal
end

