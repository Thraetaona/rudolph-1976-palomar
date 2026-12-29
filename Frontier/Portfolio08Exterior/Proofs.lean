module

public import Frontier.Portfolio08Exterior.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

noncomputable section
namespace Frontier.Portfolio08Exterior
open Set Frontier.Review02Levine Frontier.RudolphSmooth Frontier.RudolphTube
open Frontier.RudolphSingular Frontier.RudolphFilled Frontier.Portfolio08Double
open Frontier.RudolphSpace
variable {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
  {p : C(Y,M)} {s : C(Y,Y)}

private lemma separated [T2Space M] (h : Double p s) : T2Space Y := by
  constructor
  intro x y hxy
  by_cases he : p x = p y
  · exact h.cover.isSeparatedMap _ _ he hxy
  obtain ⟨a,b,ha,hb,hx,hy,hd⟩ := t2_separation he
  exact ⟨p ⁻¹' a,p ⁻¹' b,ha.preimage p.continuous,hb.preimage p.continuous,
    hx,hy,hd.preimage p⟩

private lemma compact [CompactSpace M] (h : Double p s) : CompactSpace Y := by
  have hp : IsProperMap p := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨p.continuous,?_,?_⟩
    · intro c hc
      apply (h.cover.isQuotientMap h.onto).isCoinducing.isClosed_preimage.mp
      have eq : p ⁻¹' (p '' c) = c ∪ s ⁻¹' c := by
        ext x
        constructor
        · rintro ⟨y,hy,he⟩
          rcases h.fiber _ _ he.symm with rfl | rfl
          · exact .inl hy
          · exact .inr hy
        · rintro (hx|hx)
          · exact ⟨x,hx,rfl⟩
          · exact ⟨s x,hx,h.proj x⟩
      rw [eq]
      exact hc.union (hc.preimage s.continuous)
    intro x
    obtain ⟨y,rfl⟩ := h.onto x
    apply Set.Finite.isCompact
    apply ((finite_singleton (s y)).insert y).subset
    exact fun z hz => h.fiber y z (show p z = p y from hz).symm
  exact ⟨by rw [← preimage_univ (f := p)]; exact hp.isCompact_preimage isCompact_univ⟩

private lemma trip {y : Y} (h : Double p s) (q : Path y (s y))
    {A : Set M} (hA : IsPathConnected A) (hq : ∀ t, p (q t) ∈ A) :
    IsPathConnected (p ⁻¹' A) := by
  have hj : JoinedIn (p ⁻¹' A) y (s y) := ⟨q,hq⟩
  have hy : p y ∈ A := by simpa using hq 0
  refine ⟨y,hy,?_⟩
  intro u hu
  obtain ⟨z,hz,hu'⟩ := RudolphSmoothBoundary.sheets p h.cover _ hA _ hy _ hu
  rcases h.fiber y z hz.symm with rfl | rfl
  · exact hu'.symm
  · exact hj.trans hu'.symm

private lemma knot {k d : Loop} (h : Disk k d) : Knot d := by
  have sub : circle1 ⊆ disk2 := fun _ hz => le_of_eq hz
  obtain ⟨U,hU,hu,hf⟩ := h.smooth
  refine ⟨⟨U,hU,sub.trans hu,hf⟩,fun z hz => (h.proper z (sub hz)).mpr hz,
    h.injective.mono sub,?_⟩
  intro z hz he
  have eq : Complex.I * z = 0 := h.immersion z (sub hz) (he.trans (map_zero _).symm)
  have := (mul_eq_zero.mp eq).resolve_left Complex.I_ne_zero
  change ‖z‖ = 1 at hz
  rw [this,norm_zero] at hz
  exact zero_ne_one hz

variable {x : M} {ρ : Travel x →+ ZMod 2} {W : FiberBundleCore M M (ZMod 2)}

private lemma restricted (h : Regular ρ W) (A : Set M) :
    ∃ (p : C(↥(W.proj ⁻¹' A),↥A)) (s : C(↥(W.proj ⁻¹' A),↥(W.proj ⁻¹' A))),
      Double p s ∧ (∀ y, (p y).val = W.proj y.val) ∧ (∀ y, (s y).val = deck W 1 y.val) := by
  let p : C(↥(W.proj ⁻¹' A),↥A) :=
    ⟨A.restrictPreimage W.proj,(h.cover.restrictPreimage A).continuous⟩
  let s : C(↥(W.proj ⁻¹' A),↥(W.proj ⁻¹' A)) :=
    ⟨fun z => ⟨deck W 1 z.val,z.prop⟩,((h.acts 1).comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨p,s,⟨h.cover.restrictPreimage A,?_,?_,?_,fun _ => rfl,?_⟩,fun _ => rfl,fun _ => rfl⟩
  · exact fun y => ⟨⟨⟨y.val,(0:ZMod 2)⟩,y.prop⟩,rfl⟩
  · rintro ⟨⟨y,j⟩,hy⟩
    apply Subtype.ext
    change ZMod 2 at j
    exact congrArg (fun i : ZMod 2 => (⟨y,i⟩ : W.TotalSpace))
      (show 1+(1+j) = j by rw [← add_assoc,show (1:ZMod 2)+1 = 0 by decide,zero_add])
  · rintro ⟨⟨y,j⟩,hy⟩ he
    change ZMod 2 at j
    have hj : (1:ZMod 2)+j = j := congrArg (fun z : ↥(W.proj ⁻¹' A) => (z.val.snd : ZMod 2)) he
    exact one_ne_zero (add_right_cancel (hj.trans (zero_add _).symm))
  · intro y z he
    obtain ⟨g,hg,_⟩ := h.principal y.val z.val (congrArg Subtype.val he)
    rcases ((show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) g) with rfl | rfl
    · left
      apply Subtype.ext
      have hz : deck W 0 y.val = y.val := by
        exact congrArg (fun i : ZMod 2 => (⟨y.val.proj,i⟩ : W.TotalSpace)) (@zero_add (ZMod 2) _ y.val.snd)
      exact hg.symm.trans hz
    · exact .inr (Subtype.ext hg.symm)

private lemma liftPath {A : Set M} {b : ↥A}
    (t : Path b b) {π : Travel b.val →+ ZMod 2}
    (h : Regular π W) (one : π (cls (t.map continuous_subtype_val)) = 1)
    {p : C(↥(W.proj ⁻¹' A),↥A)} {s : C(↥(W.proj ⁻¹' A),↥(W.proj ⁻¹' A))}
    (hp : ∀ y, (p y).val = W.proj y.val) (hs : ∀ y, (s y).val = deck W 1 y.val) :
    ∃ y, p y = b ∧ ∃ q : Path y (s y), ∀ u, p (q u) = t u := by
  let y : ↥(W.proj ⁻¹' A) := ⟨⟨b.val,(0:ZMod 2)⟩,b.prop⟩
  have L := h.monodromy (t.map continuous_subtype_val) 0
  rw [transport,one,zero_add] at L
  obtain ⟨q,hq⟩ := L
  have hq' : ∀ u, W.proj (q u) = (t u).val := hq
  have mem (u) : q u ∈ W.proj ⁻¹' A := by
    change W.proj (q u) ∈ A
    rw [hq']; exact (t u).prop
  let Q : Path y (s y) := ⟨⟨fun u => ⟨q u,mem u⟩,q.continuous.subtype_mk mem⟩,
    Subtype.ext q.source,Subtype.ext (q.target.trans (by rw [hs]; rfl))⟩
  exact ⟨y,Subtype.ext (hp _),Q,fun u => Subtype.ext ((hp _).trans (hq' u))⟩

theorem exterior : Exterior_Stmt := by
  intro k hk
  obtain ⟨d,e,r,hd,T,hr,all⟩ := Portfolio08Cayley.surgery k hk
  have hdd : Disk d d := {hd with rim := rfl}
  have hs : HasSum [d] d := HasSum.one d d (knot hd) (knot hd) (.refl _)
  refine ⟨d,e,r,hd,T,hr,?_⟩
  intro a ha lt
  obtain ⟨-,-,-,h₀,h₁,h₂⟩ := all a ha lt
  refine ⟨h₀,h₁,h₂,?_⟩
  intro b
  obtain ⟨hc,_,sub,conn,_,tot⟩ := body _ _ _ hs hdd _ _ T a ha lt
  obtain ⟨x,_,_,ht⟩ := integral d e r T a ha lt
  obtain ⟨t,ang,bd,ht,ht'⟩ := ht b
  obtain ⟨deg,_,m,_,_,_⟩ := RudolphSpace.cyclic _ _ hd x.val _ ht'
  let π := (Int.castAddHom (ZMod 2)).comp deg
  have one : π (cls (t.map continuous_subtype_val)) = 1 := by
    rw [AddMonoidHom.comp_apply,m.one]; rfl
  have onto : Function.Surjective π := by
    intro y
    obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
    exact ⟨n • cls (t.map continuous_subtype_val),by rw [map_zsmul,one]; simp⟩
  obtain ⟨W,H⟩ := covering _ _ hd _ π onto
  obtain ⟨p,s,hp,pr,sw⟩ := restricted H (K d e a)
  obtain ⟨y,hy,q,hq⟩ := liftPath t H one pr sw
  have econn : IsPathConnected (edge d e a) := by
    apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
    rw [edge,image_preimage_eq_inter_range,Subtype.range_coe,inter_eq_left.mpr sub]
    exact conn
  have : CompactSpace (X d e a) := isCompact_iff_compactSpace.mp hc
  refine ⟨this,econn,x,t,ht,ang,fun u => (bd u).2,_,_,p,s,hp,separated hp,compact hp,
    isPathConnected_iff_pathConnectedSpace.mp (tot H),trip hp q econn ?_,
    halves _ _ p s hp (Portfolio08Simplex.simplex _ _ ht).1, y,hy,q,hq⟩
  intro u
  rw [hq]
  exact (bd u).2

end Frontier.Portfolio08Exterior
