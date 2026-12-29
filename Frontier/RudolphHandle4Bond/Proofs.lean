module

public import Frontier.RudolphHandle4Bond.Statements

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

namespace Frontier.RudolphHandle4Bond

open Frontier.RudolphHandle4Rim Frontier.RudolphBookSatellite Frontier.RudolphBookTrace
  Frontier.RudolphSmoothBranch Frontier.RudolphBookNest Frontier.RudolphSignedBook
  Frontier.RudolphBookSum Filter Topology Frontier.RudolphCircle FreeAddCommGroup
open Set Complex Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphSmoothProfile Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink

theorem pushNull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (i : C(X,Y))
    {r : C(Circle,X)} (h : Null r) : Null (i.comp r) := by
  obtain ⟨w,hw⟩ := h
  exact ⟨push₂ i w,by rw [natural₂,hw];rfl⟩

theorem bond : Transfer_Stmt := by
  rintro X Y _ _ p q m n C D E ⟨i,hi,c,h,u,r⟩ ⟨j,hj,d,k,v⟩
  refine ⟨j.comp i,hj.comp hi,d*c^n,?_,?_,?_⟩
  · intro x
    simp only [ContinuousMap.comp_apply,k,h,mul_pow,← pow_mul,mul_comm m n,mul_assoc]
  · intro t x
    simp only [ContinuousMap.comp_apply,v,u,div_div,Nat.cast_mul]
  intro t
  obtain ⟨a,ha,ea⟩ := r t
  have mem (x : ↥(D.phase ⁻¹' {c * cis t ^ m})) :
      E.phase (j x.val) = d*c^n * cis t ^ (n*m) := by
    rw [k,show D.phase x.val = c * cis t ^ m from x.property,mul_pow,← pow_mul,
      mul_comm m n,mul_assoc]
  let f : C(↥(D.phase ⁻¹' {c * cis t ^ m}),↥(E.phase ⁻¹' {d*c^n * cis t ^ (n*m)})) :=
    ⟨fun x => ⟨j x.val,mem x⟩,by fun_prop⟩
  refine ⟨f.comp a,pushNull f ha,?_⟩
  intro x
  obtain ⟨y,hy,ey⟩ := ea x
  exact ⟨y,hy,congrArg j ey⟩

theorem weak {X : Type} [TopologicalSpace X] {D : Book X} {ts b} (h : Strong D ts b) :
    Traces D ts b := by
  intro xs t ys eq
  obtain ⟨C,a,e,inj,c,u,v,_⟩ := h xs t ys eq
  exact ⟨C,a,e,inj,c,u,v⟩

set_option maxHeartbeats 750000 in
theorem insert : Insert_Stmt := by
  intro T h p q hp hq cop A ha b
  obtain ⟨B,hb⟩ := (scale A).2 p hp
  obtain ⟨cs,ready⟩ := flow p q hp hq cop
  obtain ⟨C,hc⟩ := ready b
  obtain ⟨_,D,ld,rd⟩ := merge (U := shell p q) h.1 inter_subset_left cs (shell_cover h.1 hp cop) A B C ha hb hc.edge
  have cover := shell_cover h.1 hp cop
  have sub : MapsTo T (shell p q) (outside (cable T p q) (1/4)) := by
    intro x hx
    rw [cover]
    exact Or.inr ⟨x,hx,rfl⟩
  have ss : shell p q ⊆ solid 4 := inter_subset_left
  have L := include_of_reads hb ld continuous_subtype_val Subtype.val_injective
    (fun x => (Set.ext_iff.mp cover _).mpr (Or.inl x.property))
  let e : C(↥(shell p q),↥(outside (cable T p q) (1/4))) :=
    ⟨fun x => ⟨T x.val,sub x.property⟩,
      (continuousOn_iff_continuous_domRestrict.mp (h.1.cont.mono ss)).subtype_mk _⟩
  have R : Bond C D 1 := by
    refine ⟨e,fun x y ex => Subtype.ext (h.1.inj (ss x.property) (ss y.property)
      (congrArg Subtype.val ex)),1,?_,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact (rd x _ rfl).1
    · intro t x
      rw [Nat.cast_one,div_one]
      exact Subtype.ext ((rd x _ rfl).2 t)
    intro v
    let z := cis (v/p)
    let u (x : Circle) : Point := (x,(4:ℂ)*z)
    have nr (x) : ‖(u x).2‖ = 4 := by simp [u]
    let g : C(Circle,↥(outside T 4)) :=
      ⟨fun x => ⟨T (u x),(rim h.1 (nr x).le).mpr (nr x)⟩,
        (h.1.cont.comp_continuous (by unfold u;fun_prop) (fun x => (nr x).le)).subtype_mk _⟩
    have k (x) : A.phase (g x) = z := by
      rw [(ha _ _ (nr x) rfl).1,show (u x).2 = (4:ℂ)*z from rfl]
      rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,direction_pos (Circle.coe_ne_zero _) (by norm_num)]
      exact Circle.ext (by rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one])
    let l : C(Circle,↥(A.phase ⁻¹' {z})) := ⟨fun x => ⟨g x,k x⟩,by fun_prop⟩
    let X := ↥(A.phase ⁻¹' {z})
    have incl (x : X) : x.val.val ∈ outside (cable T p q) (1/4) := by
      rw [cover]
      exact Or.inl x.val.property
    have clk (x : X) : D.phase ⟨_,incl x⟩ = 1 * cis v ^ (1:ℕ) := by
      rw [(ld x.val _ rfl).1,hb.1,show A.phase x.val = z from x.property,pow_one,one_mul]
      exact turn_div _ hp
    let i : C(X,↥(D.phase ⁻¹' {1 * cis v ^ (1:ℕ)})) :=
      ⟨fun x => ⟨⟨_,incl x⟩,clk x⟩,by unfold X; fun_prop⟩
    let r : C(Circle,Circle) := ⟨fun x => cis (v/q)*x,by fun_prop⟩
    have ok := (RudolphHandle4Tube.fills h.1 ha z l (fun _ => rfl)).2 i
    have cyc : boundary1 (push₁ r (of turn.toContinuousMap)) = 0 := by
      rw [natural₁,boundary1,lift_apply_of]
      change push₀ _ (of (turn 1) - of (turn 0)) = _
      rw [Path.target,Path.source,sub_self,map_zero]
    refine ⟨(i.comp l).comp r,chain _ _ (ContinuousMap.Homotopic.refl _) ok _ cyc,?_⟩
    intro x
    have hx : u (r x) ∈ shell p q := by
      refine ⟨(nr _).le,?_⟩
      change 1/4 ≤ ‖value p q (u (r x))‖
      rw [value,cutoff_zero (by rw [nr]; norm_num),ofReal_zero,zero_mul,sub_zero,norm_pow,nr]
      exact le_trans (by norm_num : (1:ℝ)/4 ≤ 1) (one_le_pow₀ (by norm_num))
    exact ⟨⟨_,hx⟩,Prod.ext rfl (mul_comm _ _),rfl⟩
  refine ⟨D,?_,L,C,hc,R⟩
  intro x y hy he
  have mem : y ∈ solid (1/2) := hy.le.trans (by norm_num)
  have hs : normal p q y ∈ shell p q := by
    refine ⟨in_tube hp q mem,?_⟩
    change 1/4 ≤ ‖value p q (normal p q y)‖
    rw [(normal_value hp q mem).1,hy]
  let u : ↥(shell p q) := ⟨_,hs⟩
  obtain ⟨l,r⟩ := rd u x he
  obtain ⟨k,m⟩ := (returns _ _ hp hq b C hc).2 u y hy rfl
  refine ⟨l.trans k,fun t => ?_⟩
  exact (r t).trans (congrArg T (m t))


variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

theorem transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Book X} {B : Book Y} {w : ℝ} (h : Strong A ts w) (inc : Includes A B 1) :
    Strong B ts w := by
  intro us t vs eq
  obtain ⟨C,k,c⟩ := h _ _ _ eq
  exact ⟨C,k,by simpa using bond c inc⟩

theorem descend (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ Strong D ts w ∧ Includes A D e := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have one : e = 1 := ch
    rw [one]
    filter_upwards with ρ
    intro T _ w A h
    exact ⟨A,h,fun _ _ _ eq => by simp at eq,refl A⟩
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have rest := ih more le_rfl (gain_ne st)
    have pos := Nat.sub_pos_of_lt (lt.trans_lt st.increasing)
    have tiny : ∀ᶠ (ρ : ℝ) in 𝓝 (0:ℝ), 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖ < 1/4 := by
      have cont : Continuous (fun ρ : ℝ => 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖) := by fun_prop
      have z : 4 * ‖ratio a d t * ((0:ℝ):ℂ)^(t.β-j)‖ < 1/4 := by
        rw [ofReal_zero,zero_pow pos.ne',mul_zero,norm_zero,mul_zero]
        norm_num
      exact (cont.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds z)
    filter_upwards [rest,tiny.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),self_mem_nhdsWithin]
      with ρ next hrho hρ
    intro T ready w A ha
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    have hq := hp.trans st.positive.2
    have small := resized _ _ ready _ nz hrho.le
    have added := (satellite _ small _ _ hp hq st.primitive).1
    obtain ⟨B,hB,i⟩ := resize_keeps ready nz hrho.le ha
    obtain ⟨C,hC,j',M,hM,hc⟩ := insert small hp hq st.primitive hB (velocity ts w)
    obtain ⟨D,hD,tr,inc⟩ := next _ added w C hC
    refine ⟨D,hD,?_,?_⟩
    · intro us u vs eq
      cases us with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        have s := bond hc inc
        rw [mul_one] at s
        exact ⟨M,hM,s⟩
      | cons s us =>
        simp only [List.cons_append,List.cons.injEq] at eq
        exact tr us u vs eq.2
    · have k := compose (compose i j') inc
      rwa [mul_one,st.slope] at k

theorem tower :
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, ∃ D, Marked (model a ρ ts) (1/4) b D ∧ Strong D ts b := by
  intro m a ts ht
  filter_upwards [descend ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  intro b
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a'⟩ := init.2 (velocity ts b)
  obtain ⟨B,b',tr,_⟩ := h _ init b A a'
  exact ⟨B,b',tr⟩

theorem signed :
  ∀ k (R : Representative k), ∀ᶠ ρ in 𝓝[>] (0:ℝ), Realized R ρ ∧ ∀ s,
    let T := model R.a ρ R.ts
    ∃ U, Realizes (sign s k) U ∧ ∃ h, Transports T U (1/4) s h ∧
      ∀ b, ∃ A B, Marked T (1/4) b A ∧ Strong A R.ts b ∧
        Marked U (1/4) (oriented s b) B ∧ Preserves h A B ∧ Strong B R.ts b := by
  intro k R
  filter_upwards [RudolphSignedBook.signed k R,tower _ _ _ R.tower] with ρ h d
  refine ⟨h.1,?_⟩
  intro s
  obtain ⟨U,u,g,tr⟩ := h.2 s
  refine ⟨U,u,g,tr,?_⟩
  intro b
  obtain ⟨A,ma,ta⟩ := d b
  obtain ⟨B,mb,p⟩ := tr.2 _ _ ma
  exact ⟨A,B,ma,ta,mb,p,transfer ta (preserve p)⟩


theorem sources : Sources_Stmt := by
  intro n m K idx pos G
  have all := eventually_all.mpr (fun i => signed (K i) (G.rep i))
  filter_upwards [all] with ρ h
  have piece (j : Fin m) : ∃ U, Realizes (occurrence K idx pos j) U ∧
      let R := G.rep (idx j)
      (∃ g, Transports (model R.a ρ R.ts) U (1/4) (pos j) g) ∧
        ∃ B, Marked U (1/4) 0 B ∧ Strong B R.ts 0 := by
    obtain ⟨U,u,g,hg,law⟩ := (h (idx j)).2 (pos j)
    obtain ⟨_,B,_,_,m,_,t⟩ := law 0
    rw [show oriented (pos j) 0 = 0 by cases pos j <;> simp [oriented]] at m
    exact ⟨U,u,⟨g,hg⟩,B,m,t⟩
  choose W hw using piece
  choose A ha using fun j => (hw j).2.2
  exact ⟨W,A,⟨⟨fun i => (h i).1,fun j => ⟨(hw j).1,(hw j).2.1⟩⟩,fun j => ⟨(ha j).1,weak (ha j).2⟩⟩,fun j => (ha j).2⟩



end Frontier.RudolphHandle4Bond
end
