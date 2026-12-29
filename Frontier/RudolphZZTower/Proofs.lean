module

public import Frontier.RudolphZZTower.Statements
public import Frontier.RudolphZZSpace.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTower
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLift
  Frontier.RudolphZHolonomy Frontier.RudolphSpace
open scoped Topology
noncomputable section

section
variable {P E C : Type} [AddGroup P] [AddCommGroup E] [AddCommGroup C]
    {deg : P →+ ℤ} {t : P} {a : P → E} {b : P → C} {B : E →+ E →+ C}
    {R : Action P E} {U : Action P C}

structure Labels (deg : P →+ ℤ) (t : P) (a : P → E) (b : P → C)
    (B : E →+ E →+ C) (R : Action P E) (U : Action P C) : Prop where
  one : deg t = 1
  prod : ∀ g h, deg g = 0 → deg h = 0 →
    a (g+h) = a g + a h ∧ b (g+h) = b g + b h + B (a g) (a h)
  next : ∀ g, a (t+g-t) = R.act t (a g) ∧ b (t+g-t) = U.act t (b g)
  full : ∀ u v, ∃ g, deg g = 0 ∧ a g = u ∧ b g = v

def null (deg : P →+ ℤ) (a : P → E) (b : P → C) : Set P :=
  {g | deg g = 0 ∧ a g = 0 ∧ b g = 0}

variable (D : Labels deg t a b B R U)
include D

theorem zeroLabels : 0 ∈ null deg a b := by
  obtain ⟨u,v⟩ := D.prod 0 0 (map_zero _) (map_zero _)
  rw [add_zero] at u v
  have az : a 0 = 0 := add_left_cancel (u.symm.trans (add_zero _).symm)
  simp only [az,map_zero,add_zero] at v
  exact ⟨map_zero _,az,add_left_cancel (v.symm.trans (add_zero _).symm)⟩

theorem compare (g h : P) (hg : deg g = 0) (hh : deg h = 0) :
    g-h ∈ null deg a b ↔ a g = a h ∧ b g = b h := by
  have d : deg (g-h) = 0 := by rw [map_sub,hg,hh,sub_self]
  obtain ⟨l,r⟩ := D.prod _ _ d hh
  rw [sub_add_cancel] at l r
  constructor
  · rintro ⟨_,u,v⟩
    rw [l,r,u,v,map_zero,AddMonoidHom.zero_apply,zero_add,zero_add,add_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨u,v⟩
    have x : a (g-h) = 0 := add_right_cancel (l.symm.trans (u.trans (zero_add _).symm))
    rw [x,map_zero,AddMonoidHom.zero_apply,add_zero] at r
    exact ⟨d,x,add_right_cancel (r.symm.trans (v.trans (zero_add _).symm))⟩

def K (D : Labels deg t a b B R U) : AddSubgroup P :=
  AddSubgroup.ofSub (null deg a b) ⟨0,zeroLabels D⟩ (by
    rintro g ⟨d,u,v⟩ h ⟨e,w,z⟩
    rw [← sub_eq_add_neg]
    exact (compare D g h d e).mpr ⟨u.trans w.symm,v.trans z.symm⟩)

theorem stable (g : P) : t+g-t ∈ K D ↔ g ∈ K D := by
  have test {M : Type} [AddCommGroup M] (A : Action P M) (u : M) :
      A.act t u = 0 ↔ u = 0 := by
    constructor
    · intro h
      have e := A.law (-t) t u
      rw [neg_add_cancel,A.zero,h,map_zero] at e
      exact e
    · rintro rfl; exact map_zero _
  change (deg _ = 0 ∧ a _ = 0 ∧ b _ = 0) ↔ (deg _ = 0 ∧ a _ = 0 ∧ b _ = 0)
  rw [map_sub,map_add,add_sub_cancel_left,(D.next g).1,(D.next g).2,test R,test U]

theorem normal : (K D).Normal := by
  constructor
  intro n hn g
  have shift (j : ℤ) : j • t + n - j • t ∈ K D := by
    induction j using Int.induction_on with
    | zero => simpa using hn
    | succ i ih =>
      have e : ((i:ℤ)+1) • t = t + (i:ℤ) • t := by rw [add_comm,add_zsmul,one_zsmul]
      simpa only [e,sub_eq_add_neg,neg_add_rev,add_assoc] using (stable D _).mpr ih
    | pred i ih =>
      have e : (-(i:ℤ)-1) • t = -t + (-(i:ℤ)) • t := by
        rw [sub_eq_add_neg,add_comm,add_zsmul,neg_zsmul,one_zsmul]
      apply (stable D _).mp
      rw [e]
      simpa only [sub_eq_add_neg,neg_add_rev,neg_neg,add_assoc,add_neg_cancel_left,add_neg_cancel,add_zero] using ih
  let m := deg g • t
  have h : deg (g-m) = 0 := by simp [m,D.one]
  have s : m+n-m ∈ null deg a b := shift (deg g)
  have h' : deg (g-m+(m+n-m)) = 0 := by rw [map_add,h,s.1,add_zero]
  have q : g-m+(m+n-m)-(g-m) ∈ K D := by
    apply (compare D _ _ h' h).mpr
    obtain ⟨u,v⟩ := D.prod _ _ h s.1
    rw [u,v,s.2.1,s.2.2,map_zero,add_zero,add_zero,add_zero]
    exact ⟨rfl,rfl⟩
  rw [← add_sub_assoc,← add_assoc,sub_add_cancel,sub_eq_add_neg (g+n),
    sub_eq_add_neg _ (g-m),neg_sub,← add_sub_assoc,add_assoc (g+n),neg_add_cancel,add_zero,sub_eq_add_neg] at q
  exact q


theorem quotient :
    ∃ (L : Type) (_ : AddGroup L) (π : P →+ L) (l : L →+ ℤ)
      (e : l.ker ≃ (E × C)), Function.Surjective π ∧
    ∃ hl : ∀ g, l (π g) = deg g,
      (∀ g (h : deg g = 0), e ⟨π g,(hl g).trans h⟩ = (a g,b g)) ∧
      ∀ u v, e (u+v) = law B (e u) (e v) := by
  let _ := normal D
  let π := QuotientAddGroup.mk' (K D)
  let l := QuotientAddGroup.lift (K D) deg (fun _ h => h.1)
  have hl (g : P) : l (π g) = deg g := rfl
  have sur := QuotientAddGroup.mk'_surjective (K D)
  have rep (u : l.ker) : ∃ g, π g = u.val := sur _
  choose r hr using rep
  have dr (u : l.ker) : deg (r u) = 0 := by rw [← hl,hr]; exact u.property
  let f (u : l.ker) := (a (r u),b (r u))
  have eq (u : l.ker) (g : P) (hg : π g = u.val) : f u = (a g,b g) := by
    have d : deg g = 0 := by rw [← hl,hg]; exact u.property
    exact Prod.ext_iff.mpr ((compare D _ _ (dr u) d).mp
      (QuotientAddGroup.eq_iff_sub_mem.mp ((hr u).trans hg.symm)))
  have bij : Function.Bijective f := by
    constructor
    · intro u v e
      have h : π (r u) = π (r v) :=
        QuotientAddGroup.eq_iff_sub_mem.mpr ((compare D _ _ (dr u) (dr v)).mpr
          (Prod.ext_iff.mp e))
      rw [hr,hr] at h
      exact Subtype.ext h
    · rintro ⟨u,v⟩
      obtain ⟨g,d,rfl,rfl⟩ := D.full u v
      exact ⟨⟨π g,(hl g).trans d⟩,eq _ _ rfl⟩
  refine ⟨_,_,π,l,Equiv.ofBijective f bij,sur,hl,fun g _ => eq _ g rfl,?_⟩
  intro u v
  change f (u+v) = law B (f u) (f v)
  rw [eq (u+v) (r u + r v) (by rw [map_add,hr,hr]; rfl)]
  exact Prod.ext_iff.mpr (D.prod _ _ (dr u) (dr v))
end

section
variable {X L : Type} [TopologicalSpace X] [AddGroup L] [TopologicalSpace L] {x : X}
    {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X L} {l : L →+ ℤ}
    {deg : Travel x →+ ℤ} {π : Travel x →+ L}

theorem further (base : Regular deg Z) (full : Regular π W)
    (sur : Function.Surjective l) (cont : Continuous (forget Z W l)) :
    IsCoveringMap (forget Z W l) ∧ ∀ z, Nonempty ((forget Z W l ⁻¹' {z}) ≃ l.ker) := by
  let f := forget Z W l
  have onto : Function.Surjective f := by
    rintro ⟨y,i⟩
    change ℤ at i
    obtain ⟨v,rfl⟩ := sur i
    exact ⟨⟨y,v⟩,rfl⟩
  have loc : IsLocalHomeomorph f :=
    IsLocalHomeomorph.of_comp (g := Z.proj) full.cover.isLocalHomeomorph
      base.cover.isLocalHomeomorph cont
  let _ : AddAction l.ker W.TotalSpace := {
    vadd := fun g => RudolphSpace.deck W g.val
    zero_vadd := by
      rintro ⟨y,u⟩
      change L at u
      change (⟨y,0+u⟩ : W.TotalSpace) = ⟨y,u⟩
      exact congrArg (fun v : L => (⟨y,v⟩ : W.TotalSpace)) (zero_add u)
    add_vadd := by
      rintro g h ⟨y,u⟩
      change L at u
      change (⟨y,g.val+h.val+u⟩ : W.TotalSpace) = ⟨y,g.val+(h.val+u)⟩
      rw [add_assoc] }
  have act (g : l.ker) (z : W.TotalSpace) : f (g +ᵥ z) = f z := by
    obtain ⟨y,u⟩ := z
    change L at u
    change (⟨y,l (g.val+u)⟩ : Z.TotalSpace) = ⟨y,l u⟩
    rw [map_add,show l g.val = 0 from g.property,zero_add]
  have free (g h : l.ker) (z : W.TotalSpace) (e : g +ᵥ z = h +ᵥ z) : g = h := by
    obtain ⟨y,u⟩ := z
    change L at u
    have a : g.val+u = h.val+u := congrArg (fun w : W.TotalSpace => (show L from w.snd)) e
    exact Subtype.ext (add_right_cancel a)
  have trans (u v : W.TotalSpace) (e : f u = f v) : ∃ g : l.ker, g +ᵥ v = u := by
    obtain ⟨y,a⟩ := u
    obtain ⟨z,b⟩ := v
    change L at a b
    have h : y = z := congrArg Z.proj e
    subst z
    have eq : l a = l b := congrArg (fun w : Z.TotalSpace => (show ℤ from w.snd)) e
    refine ⟨⟨a-b,show l (a-b) = 0 by rw [map_sub,eq,sub_self]⟩,?_⟩
    change (⟨y,a-b+b⟩ : W.TotalSpace) = ⟨y,a⟩
    rw [sub_add_cancel]
  have cov : IsAddQuotientCoveringMap f l.ker := by
    refine ⟨loc.isOpenMap.isQuotientMap cont onto,⟨fun g => full.acts g.val⟩,?_,?_⟩
    · intro u v
      exact ⟨trans u v,fun ⟨g,h⟩ => h ▸ act g v⟩
    · intro z
      obtain ⟨V,hV,hz,inj⟩ := loc.isLocallyInjective z
      refine ⟨V,hV.mem_nhds hz,?_⟩
      rintro g ⟨_,⟨p,hp,rfl⟩,hg⟩
      exact free g 0 p ((inj hg hp (act g p)).trans (zero_vadd _ _).symm)
  refine ⟨cov.isCoveringMap _ _,?_⟩
  intro z
  obtain ⟨u,hu⟩ := onto z
  let r : l.ker → ↥(f ⁻¹' {z}) := fun g => ⟨g +ᵥ u,(act g u).trans hu⟩
  have bij : Function.Bijective r := by
    refine ⟨fun g h e => free g h u (congrArg Subtype.val e),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨g,hg⟩ := trans v u ((show f v = z from hv).trans hu.symm)
    exact ⟨g,Subtype.ext hg⟩
  exact ⟨(Equiv.ofBijective r bij).symm⟩
end

theorem tower : Tower_Stmt := by
  intro k d h x t integral
  let : PathConnectedSpace ↥(complement d) :=
    isPathConnected_iff_pathConnectedSpace.mp (Frontier.RudolphSmooth.exterior k d h).1
  obtain ⟨deg,m,_,main⟩ := epimorphism t integral
  have onto : Function.Surjective deg := fun n => ⟨n • cls t,by rw [map_zsmul,m.one]; simp⟩
  obtain ⟨Z,reg,refineAll⟩ := synchronized k d h x deg onto
  refine ⟨deg,Z,m,reg,?_⟩
  intro E V _ _ R U δ n a B filt half image span
  obtain ⟨b,_,prod,turn,full,words⟩ := main R U δ n a B filt half image span
  let D : Labels deg (cls t) a b B R U := ⟨m.one,prod,turn,full⟩
  obtain ⟨L,add,π,l,e,sur,hl,eq,mul⟩ := quotient D
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  obtain ⟨W,rw',hc⟩ := refineAll π l sur hl
  have onto' : Function.Surjective l := by
    intro n
    obtain ⟨g,hg⟩ := onto n
    exact ⟨π g,(hl g).trans hg⟩
  obtain ⟨cov,fib⟩ := further reg rw' onto' hc
  refine ⟨⟨L,π,sur,l,hl,W,rw',cov,fun z => (Classical.choice (fib z)).trans e,
    e,mul,fun g hg => congrArg Prod.fst (eq g hg),?_,?_⟩⟩
  · intro g hg hg'
    dsimp only
    rw [eq _ hg',eq g hg]
    exact Prod.ext_iff.mpr (turn g)
  · intro w hw
    obtain ⟨d',u,v⟩ := words w hw
    exact ⟨d',(eq _ d').trans (Prod.ext u v)⟩

end
end Frontier.RudolphTower
