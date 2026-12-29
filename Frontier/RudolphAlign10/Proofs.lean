module

public import Frontier.RudolphAlign10.Statements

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
namespace Frontier.RudolphAlign10


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
theorem transfer : Transfer_Stmt := by
  rintro a ρ ts U s h tr A B pres H
  let T := model a ρ ts
  obtain ⟨label,all,tag⟩ := H.2
  have moved (s) (y) (ne : ¬ Turns B s y) : ¬ Turns A s (h.symm y) := by
    intro e
    apply ne
    unfold Turns at e ⊢
    have k := pres.2 s (h.symm y)
    rwa [e,h.apply_symm_apply] at k
  let j : C(↥(outside T (1/4)),↥(outside U (1/4))) := ⟨h,h.continuous⟩
  have ii : Inc A B 1 j := by
    refine ⟨h.injective,1,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact pres.1 x
    intro t x
    rw [Nat.cast_one,div_one]
    exact pres.2 t x
  refine ⟨⟨A,H,ii⟩,?_,label ∘ h.symm,fun s clk x _ ne => all s clk _ (mem_univ _) (moved s x ne),?_⟩
  · intro x z w e
    have nh : ‖((1/4:ℂ)*(w:ℂ))‖ = 1/4 := by rw [norm_mul,Circle.norm_coe]; norm_num
    exact (tr.1 x (z,(1/4:ℂ)*w) nh).mp e
  intro xs t ys eq
  obtain ⟨C,e,pat,inc,cl,ef,_,marks,cov⟩ := tag xs t ys eq
  have new := RudolphHandles5Socket.shift inc ii
  rw [one_mul] at new
  refine ⟨C,j.comp e,pat,new,?_,fun y => ⟨e y,ef y,rfl⟩,fun x => ⟨?_,mem_univ _⟩,?_⟩
  · intro x hx
    obtain ⟨op,av⟩ := cl x hx
    refine ⟨post e j h.isEmbedding op ?_,?_⟩
    · have hr : range j = univ := Set.range_eq_univ.mpr h.surjective
      rw [hr,interior_univ]
      exact mem_univ _
    rintro ⟨u,hu,eu⟩
    have len : ‖u.2‖ = 1/4 := le_antisymm hu (le_of_not_gt (fun lt =>
      (h (e x)).property.2 ⟨u,lt,eu⟩))
    have eq' := (tr.1 (e x) (RudolphSignedBook.flip s u) len).mpr (by
      rw [show RudolphSignedBook.flip s (RudolphSignedBook.flip s u) = u by cases s <;> simp [RudolphSignedBook.flip]]
      exact eu.symm)
    exact av ⟨RudolphSignedBook.flip s u,hu,eq'.symm⟩
  · change label (h.symm (h (e x))) = _
    rw [h.symm_apply_apply]
    exact (marks x).1
  intro s clk y _ ne lbl
  obtain ⟨x,hx⟩ := cov s clk (h.symm y) (mem_univ _) (moved s y ne) lbl
  exact ⟨x,(congrArg h hx).trans (h.apply_symm_apply y)⟩

open Frontier.RudolphZRoots Frontier.RudolphTrace
variable {N : ℕ} {F : Forest N} {S : ℕ} {s : List Stage}
    {i : Fin N} {xs ys : List Stage} {t : Stage}

/-- Identify the first larger-count node on the inside with its actual
outside neighbour. Repeated occurrences are distinguished by root. -/
private theorem adjacent (num : Numeric F S) (pw : s.Pairwise (fun t u => u.after < t.after))
    (profileEq : profile F (F.root i) = spine s)
    (eq : s = xs ++ t :: ys) (n : t.after = F.copies i) :
    oriented (F.positive (F.root i)) (velocity ys 0) = turns (F.incoming i) := by
  have node (u : Stage) (hu : u ∈ s) :
      ∃ j, F.root j = F.root i ∧ F.copies j = u.after ∧ F.p j = u.p ∧ F.q j = u.q := by
    have mem : row u ∈ profile F (F.root i) := by
      rw [profileEq,spine]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hu)
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp mem
    simp only [row,Prod.mk.injEq] at h
    exact ⟨j,(Finset.mem_filter.mp hj).2,h⟩
  subst s
  obtain ⟨_,tail,high⟩ := List.pairwise_append.mp pw
  obtain ⟨down,low⟩ := List.pairwise_cons.mp tail
  rcases num.step i with ⟨root,angle⟩|⟨j,same,step,_,angle,next⟩
  · have one : t.after = 1 := n.trans ((congrArg F.copies root).trans (num.top i).1)
    cases ys with
    | nil => simp [velocity,angle,turns,oriented]
    | cons u us =>
      obtain ⟨j,_,nj,_⟩ := node u (by simp)
      have hp := num.level j
      have lt := down u (by simp)
      omega
  · have lt : F.copies j < t.after := by
      rw [n,step]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left
        (show 1 < F.p j from (num.size _).1) (num.level j)
    have mem : (F.copies j,F.p j,F.q j) ∈ spine (xs ++ t :: ys) := by
      rw [← profileEq]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same⟩,rfl⟩
    obtain ⟨v,hv,ev⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
    have nv : v.after = F.copies j := congrArg Prod.fst ev
    have vy : v ∈ ys := by
      rcases List.mem_append.mp hv with vu|vu
      · have bad := high _ vu t (List.mem_cons_self)
        omega
      rcases List.mem_cons.mp vu with rfl|u
      · omega
      exact u
    cases ys with
    | nil => simp at vy
    | cons u us =>
      obtain ⟨k,hk,nk,pk,qk⟩ := node u (by simp)
      have uk : F.copies k < F.copies i := by rw [nk,← n]; exact down _ (by simp)
      have below : F.Below k i := ⟨hk.symm,uk.le⟩
      have ne : k ≠ i := fun e => uk.ne (congrArg F.copies e)
      have lower := (next k below ne).2
      have le : v.after ≤ u.after := by
        rcases List.mem_cons.mp vy with rfl|hv
        · exact le_rfl
        exact ((List.pairwise_cons.mp low).1 v hv).le
      have jk := num.unique j k (same.trans hk.symm) (by omega)
      rw [angle,jk,pk,qk]
      cases F.positive (F.root i) <;> simp [velocity,turns,oriented,neg_div]


set_option maxHeartbeats 1800000 in
theorem line : Line_Stmt := by
  intro n m K idx pos G ρ W A ready root d e r a tube ha lt side P _ _ i j L Q fit D cap J ext disk leaves roots
  obtain ⟨g,inj,eg,gl⟩ := RudolphHandles5Cover.embed ready tube ha lt L fit cap
  have restrict (k : Fin m) (u : Piece W k) (t : ℝ) :
      D.flow.go (t,g ⟨k,u⟩) = g ⟨k,(A k).flow.go (t,u)⟩ := by
    obtain ⟨f,⟨_,_,_,v⟩,ef,_⟩ := gl k
    rw [← ef,← ef,v,Nat.cast_one,div_one]
  have moved (x) (ne : ¬ Turns D G.S x) :
      ∃ k, ∃ u : Piece W k, x = g ⟨k,u⟩ ∧ ¬ Turns (A k) G.S u := by
    obtain ⟨v,hv⟩ := Circle.exp_surjective (D.phase x)
    let r := v/(2*Real.pi)
    have hr : cis r = D.phase x := by
      change Circle.exp (v/(2*Real.pi) * (2*Real.pi)) = _
      rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
      exact hv
    have p : D.flow.go (-r,x) ∈ page D.phase := by
      change D.phase (D.flow.go (-r,x)) = 1
      rw [D.advance,← hr,← cis_add,neg_add_cancel,cis_zero]
    let y : ↥(page D.phase) := ⟨_,p⟩
    have eq : D.flow.go (r,y.val) = x := by
      change D.flow.go (r,D.flow.go (-r,x)) = x
      rw [D.flow.add,add_neg_cancel,D.flow.start]
    have ny : ¬ Turns D G.S y.val := by
      intro yes
      apply ne
      unfold Turns at yes ⊢
      rw [← eq,D.flow.add,add_comm,← D.flow.add,yes]
    have piece : y.val.val.val ∈ range i := by
      obtain ⟨w,ew⟩ := J.surjective y
      obtain ⟨z,rfl⟩ := Quot.exists_rep w
      cases z with
      | inr z =>
        have one : Turns D 1 y.val := by
          unfold Turns
          rw [← ew,Nat.cast_one,disk]
        exact (ny (multi (one_dvd _) one)).elim
      | inl z =>
        have atY : y.val.val.val = z.val.val := by
          rw [← ew]
          simpa only [D.flow.start,Q.flow.start] using ext z 0
        rw [atY]
        obtain hi|⟨⟨a,b⟩,ev⟩ := (Set.ext_iff.mp L.cover _).mp z.val.property
        · exact hi
        apply (ny _).elim
        apply Subtype.ext
        apply Subtype.ext
        rw [atY,← ew,ext,(fit.2 _ _ _ ev.symm).2,RudolphCaps5Band.integral,one_mul,ev]
    obtain ⟨⟨k,u⟩,eu⟩ := piece
    have yx : y.val = g ⟨k,u⟩ := Subtype.ext (Subtype.ext (eu.symm.trans (eg _).symm))
    rw [yx,restrict] at eq
    refine ⟨k,_,eq.symm,?_⟩
    intro bad
    apply ne
    unfold Turns at bad ⊢
    rw [← eq,restrict,bad]
  choose u tw tr pres deep fixed using root
  let h : ∀ k, C(Model (G.rep (idx k)).a ρ (G.rep (idx k)).ts,Piece W k) :=
    fun k => ⟨u k,(u k).continuous⟩
  have attached (k) : AttachedAt (pos k) (G.rep (idx k)).a ρ (G.rep (idx k)).ts (A k) (h k) :=
    transfer (tr k) (pres k) (fixed k)
  choose orig faceEq sep using attached
  choose label tags using sep
  choose f inc' ef openf using gl
  let γ : Places G ρ ↥(full d e a) := fun k => (f k).comp (h k)
  have anchor : Anchor G ρ D (fun k z => j (leaves k z,1)) (fun y => y.val.val) γ := by
    intro k x z w eq ph
    obtain ⟨u,hu,joint⟩ := roots k (longitude (pos k) z) w
    have eu : h k x = u := Subtype.ext ((faceEq k _ _ _ eq).trans hu.symm)
    have edge : (γ k x).val.val = j (leaves k (longitude (pos k) z),w) := by
      change (f k (h k x)).val.val = _
      rw [ef,eg,eu,joint]
    have mem : j (leaves k (longitude (pos k) z),w) ∈ outer e a := by
      rw [L.cover]
      exact Or.inr (mem_range_self _)
    let v : ↥(outer e a) := ⟨_,mem⟩
    obtain ⟨u',_,prop,_⟩ := RudolphBookActual.capping cap
    have same : u' v = γ k x := Subtype.ext (Subtype.ext ((prop _).1.trans edge.symm))
    have one : w = 1 := (fit.2 v _ _ rfl).1.symm.trans
      ((prop v).2.symm.trans ((congrArg D.phase same).trans ph))
    rw [one] at edge
    exact edge
  have linked : OnLayout G ρ A i D γ := by
    intro k
    have through (x) : (γ k x).val.val = i ⟨k,u k x⟩ :=
      (congrArg (fun y : ↥(full d e a) => y.val.val) (ef k (h k x))).trans (eg _)
    refine ⟨u k,tw k,tr k,pres k,deep k,through,?_,?_⟩
    · intro x
      have mem : i ⟨k,u k x⟩ ∈ outer e a := by
        rw [L.cover]
        exact Or.inl (mem_range_self _)
      let y : ↥(outer e a) := ⟨_,mem⟩
      obtain ⟨p,_,data,_⟩ := RudolphBookActual.capping cap
      have same : p y = γ k x := Subtype.ext (Subtype.ext ((data y).1.trans (through x).symm))
      rw [← same,(data y).2,(fit.1 k (u k x) y rfl).1,(pres k).1]
    intro t x
    change D.flow.go (t,f k (u k x)) = f k (u k ((tw k).flow.go (t,x)))
    rw [ef,restrict,(pres k).2,ef]
  refine ⟨γ,⟨fun k => transferInc (orig k) (inc' k),anchor,?_⟩,linked⟩
  let name := fun x : PiecesOf W => some (x.1,label x.1 x.2)
  let names := Function.extend g name (fun _ => none)
  have on (x) : names (g x) = some (x.1,label x.1 x.2) := inj.extend_apply _ _ _
  refine ⟨names,?_,?_⟩
  · intro x ne
    obtain ⟨k,u,rfl,no⟩ := moved x ne
    have mem := (tags k).1 _ (clock G k) _ (mem_univ _) no
    have good : (k,label k u) ∈ RudolphSmoothForest.nodes
        (fun j => spine (G.rep (idx j)).ts) := by
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_image.mpr ⟨_,mem,rfl⟩⟩
    refine ⟨G.label.number.symm ⟨_,good⟩,?_⟩
    rw [on,G.label.number.apply_symm_apply]
  intro l
  let k := (G.label.number l).val.1
  let R := G.rep (idx k)
  have pr : profile G.D (G.D.root l) = spine R.ts := by
    rw [G.label.above,G.label.readback]
  have mem : (G.D.copies l,G.D.p l,G.D.q l) ∈ spine R.ts := by
    rw [← pr]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  have inc0 := adjacent (G.label.numeric G.D.block) (RudolphSurface7PSweep.ordered R.tower.1).2 pr eq (congrArg Prod.fst et)
  obtain ⟨C,u,pat,inc,cl,coords,mark,cov⟩ := (tags k).2 xs t ys eq
  let fk := f k
  have fh : f k = fk := rfl
  have incK := inc' k
  have efK := ef k
  have openK := openf k
  rw [fh] at incK efK openK
  have id (x) : names ((fk.comp u) x) = some (G.label.number l).val := by
    rw [ContinuousMap.comp_apply,efK,on,(mark x).1,et,← G.label.entry]
  have reaches (x) (ne : ¬ Turns D G.S x) (hx : names x = some (G.label.number l).val) :
      x ∈ range (fk.comp u) := by
    obtain ⟨j,y,rfl,no⟩ := moved x ne
    rw [on] at hx
    have jk : j = k := congrArg Prod.fst (Option.some.inj hx)
    subst j
    have lbl : label k y = row t :=
      (congrArg Prod.snd (Option.some.inj hx)).trans ((G.label.entry _).trans et.symm)
    obtain ⟨w,ew⟩ := cov _ (clock G k) _ (mem_univ _) no lbl
    exact ⟨w,(congrArg fk ew).trans (efK _)⟩
  have same := RudolphHandles5Socket.shift inc incK
  rw [one_mul] at same
  simp only [row,Prod.mk.injEq] at et
  rw [← et.1,← et.2.1,← et.2.2]
  refine ⟨_,C,fk.comp u,pat,same,?_,⟨xs,t,ys,eq,rfl,?_⟩,id,inc0,reaches⟩
  case refine_2 =>
    intro y
    obtain ⟨z,ez,uz⟩ := coords y
    refine ⟨z,ez,?_⟩
    change fk (u y) = f k (h k z)
    rw [fh,uz]
  intro x hx
  let _ : CompactSpace (Piece W k) := isCompact_iff_compactSpace.mp (ready k).1.compact
  exact ⟨post u fk (fk.continuous.isClosedEmbedding incK.1).isEmbedding
    (cl x hx).1 (openK _ (cl x hx).2),notMem_empty _⟩

private theorem annuliAt {X : Type} [TopologicalSpace X] {D : Book X} {n p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (cop : p.Coprime q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C)
    {i : C(↥(shell p q),X)} (h : Site C D n i) (s : Bool) :
    ∃ f : Annuli D n p q b s, f.place = i := by
  obtain ⟨inj,c,ph,mo,_⟩ := h
  obtain ⟨L⟩ := slots n hn c
  let f : C(Rings n,X) := i.comp ⟨_,cont hp q s L⟩
  have member (v z : Circle) (r : Radial) :
      D.phase (i (point hp q s v z r)) = c * v ^ n := by
    rw [ph,pat.phase]
    change c * direction (value p q (location p q s v z r)) ^ n = _
    rw [loc_value hp,unit]
  have move (k : ℕ) (j : Fin n) (z : Circle) (r : Radial) :
      D.flow.go (k,f (j,z,r)) = f (L.step^[k] j,cis ((k/(n:ℝ))*rate p q b s r) * z,r) := by
    let v := L.label j
    change D.flow.go (k,i (point hp q s v z r)) = i (point hp q s (L.label (L.step^[k] j))
      (cis ((k/(n:ℝ))*rate p q b s r) * z) r)
    rw [mo]
    apply congrArg i
    apply Subtype.ext
    rw [pat.collar _ _ (coord s v z r) rfl,twist,L.turn]
    rfl
  refine ⟨⟨c,L,i,inj,f,inj.comp (inject hp cop s L),?_,?_,?_,move,?_⟩,rfl⟩
  · rintro ⟨j,z,r⟩
    exact (member _ _ _).trans (L.one j)
  · intro j z r
    exact ⟨point hp q s (L.label j) z r,rfl,rfl⟩
  · intro v z r y e h
    have ey : y = point hp q s v z r := Subtype.ext e
    rw [ey,member] at h
    obtain ⟨j,eq⟩ := L.onto v h
    refine ⟨j,eq,?_⟩
    rw [ey,← eq]
    rfl
  intro j z r
  rw [move,L.cycle,div_self (by positivity : (n:ℝ) ≠ 0),one_mul]


set_option maxHeartbeats 3500000 in
theorem exactSelect : Select_Stmt := by
  rintro X _ _ n m K idx pos A D Z h x G ρ l f₀ γ ⟨source,anc,tag,cov,sites⟩ J hj R
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  suffices every : ∀ i, ∃ V : Cut G.D i R,
      (∃ C, Pattern (G.D.p i) (G.D.q i) V.b C ∧ Site C D (G.D.copies i) V.family.place) ∧
      Clear V.family.place ∅ ∧
      Coordinates (γ (G.label.number i).val.1) (G.D.copies i) (G.D.p i) (G.D.q i) V.family.place ∧
      (∀ y, tag (V.family.place y) = some (G.label.number i).val) ∧
      (∀ u, (J (V.circles u)).val = V.family.chart u) ∧
      (∀ x, ¬ Turns D G.S x → tag x = some (G.label.number i).val → x ∈ range V.family.place) by
    choose V good using every
    have placed : RudolphCaps5Cuts.Placed G J V := by
      refine ⟨tag,fun i => ?_⟩
      obtain ⟨a,b,_,c,d,_⟩ := good i
      exact ⟨a,b,c,d⟩
    have covered : Covered (G := G) V G.S := by
      intro y ne
      obtain ⟨i,e⟩ := cov y ne
      exact ⟨i,(good i).2.2.2.2.2 _ ne e⟩
    refine ⟨V,⟨⟨placed,covered,(RudolphCaps5Trim.compact placed).2.2,fun s div =>
      (RudolphCaps5Trim.periodic placed hj div).2 ?_⟩,γ,source,fun i => (good i).2.2.1⟩,?_,
      fun i => ⟨(good i).2.2.1,(good i).2.2.2.2.1⟩⟩
    · exact fun y ne => covered y (fun f => ne (multi div f))
    intro k c z
    let i := (G.label.root k).val
    have idr : G.D.root i = i := (G.label.root k).property
    have lev := (num.top i).1
    rw [idr] at lev
    have slot : (G.label.number i).val.1 = k :=
      G.label.root.injective (Subtype.ext ((G.label.above i).symm.trans idr))
    have sg : G.D.positive (G.D.root i) = pos k := by rw [idr]; exact G.label.rootSign k
    have co := (good i).2.2.1
    rw [slot] at co
    obtain ⟨xs,t,ys,eq,et,atSite⟩ := co
    have ht : t.after = 1 := (congrArg Prod.fst et).trans lev
    have emp := last G k eq ht
    subst ys
    have pq : t.p = G.D.p i ∧ t.q = G.D.q i := by
      simpa only [row,Prod.mk.injEq] using (congrArg Prod.snd et)
    obtain ⟨y,ey,hy⟩ := (V i).family.inside c z inner
    obtain ⟨u,eu,hu⟩ := atSite y
    have data : (J (seam (V i) inner c z)).val = γ k u :=
      ((good i).2.2.2.2.1 (c,z,inner)).trans (hy.trans hu)
    let w := (V i).family.slots.label c
    have faceEq : u.val = face (model (G.rep (idx k)).a ρ (G.rep (idx k)).ts)
        (longitude (pos k) z) w := by
      rw [eu,ey]
      change shellAt _ _ _ _ (location _ _ _ w z _) = _
      generalize w = v
      rw [sg]
      unfold face model
      rw [eq,RudolphSurface7MTower.nextChart]
      simp only [location,RudolphBookCyclic.inner,ofReal_div,ofReal_one,ofReal_ofNat]
      rw [← pq.1,← pq.2]
      rfl
    have ph : D.phase (γ k u) = 1 := by
      rw [← data]
      exact (J _).property
    rw [data, anc k u _ _ faceEq ph]
    cases pos k <;> simp [longitude]
  intro i
  obtain ⟨b,C,e,pat,site,cl,coords,labels,inc,reach⟩ := sites i
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  obtain ⟨f,rfl⟩ := annuliAt (num.level i) hp (num.coprime i) pat site (G.D.positive (G.D.root i))
  have first := ((endpoints (G.D.p i) (G.D.q i) b _ RudolphBookCyclic.inner).1 rfl).trans inc
  have last : rate (G.D.p i) (G.D.q i) b (G.D.positive (G.D.root i)) outerRim =
      turns (G.D.outgoing i) := by
    rw [(endpoints _ _ _ _ outerRim).2 rfl,Frontier.RudolphTowers.Forest.outgoing]
    cases G.D.positive (G.D.root i) <;> simp [turns,oriented,neg_div]
  let F : C(Rings (G.D.copies i), Slice Z A h) :=
    ⟨fun y => J.symm ⟨f.chart y,f.inPage y⟩,J.symm.continuous.comp
      (f.chart.continuous.subtype_mk _)⟩
  have defn (y) : J (F y) = ⟨f.chart y,f.inPage y⟩ := J.apply_symm_apply _
  have above (y) : Z.proj (F y).val = (f.chart y).val := by
    rw [← hj,defn]
  have inj : Function.Injective F := by
    intro y z e
    apply f.inj
    exact Subtype.ext ((above y).symm.trans ((congrArg (fun u : Slice Z A h => Z.proj u.val) e).trans
      (above z)))
  have push (k : ℕ) (u v) (ev : D.flow.go (k,f.chart u) = f.chart v) :
      R.act k (F u) = F v := by
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [hj,hj,R.above,above v]
    have e : (⟨Z.proj (F u).val,(F u).property.1⟩ : ↥A) = f.chart u := Subtype.ext (above _)
    rw [e,AddMonoidHom.id_apply,Int.cast_natCast,ev]
  refine ⟨⟨b,f,first,last,F,inj,above,?_,?_,?_⟩,⟨C,pat,site⟩,cl,coords,labels,(fun u => congrArg Subtype.val (defn u)),reach⟩
  · intro k j z r
    exact push k _ _ (f.moves k j z r)
  · intro j z
    apply push
    rw [f.after,first]
    rfl
  intro j z
  apply push
  rw [f.after,last]
  rfl




end Frontier.RudolphAlign10
end
