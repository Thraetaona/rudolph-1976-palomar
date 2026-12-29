module

public import Frontier.RudolphHeight.Statements
public import Frontier.RudolphZZZStep.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHeight
open Frontier.RudolphSingular Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTower
  Frontier.RudolphStep Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open Topology Filter Set
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [TopologicalSpace G]
  {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}

theorem localSection (r : Regular π W) (b : X) :
    ∃ (U : Set X) (s : X → W.TotalSpace), IsOpen U ∧ b ∈ U ∧
      ContinuousOn s U ∧ ∀ a ∈ U, W.proj (s a) = a := by
  obtain ⟨y, hy⟩ := r.onto b
  obtain ⟨e, he, ep⟩ := r.cover.isLocalHomeomorph y
  refine ⟨e.target, e.symm, e.open_target, ?_, e.continuousOn_symm, ?_⟩
  · rw [← hy, ep]
    exact e.map_source he
  · intro a ha
    rw [ep]
    exact e.right_inv ha

private def pull {ι : Type} (p : Y → X) (hp : Continuous p)
    (f : PartitionOfUnity ι X univ) : PartitionOfUnity ι Y univ where
  toFun i := (f i).comp ⟨p,hp⟩
  locallyFinite' := f.locallyFinite.preimage_continuous hp
  nonneg' := fun i y => f.nonneg i (p y)
  sum_eq_one' y _ := f.sum_eq_one (mem_univ (p y))
  sum_le_one' y := f.sum_le_one (p y)

variable {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ}

private def sheet (Z : FiberBundleCore X X ℤ) (y : Z.TotalSpace) : ℤ := y.snd

/-- The difference is locally constant even when neither sheet label is continuous. -/
private def chart (Z : FiberBundleCore X X ℤ) (s : X → Z.TotalSpace) (y : Z.TotalSpace) : ℝ :=
  ((sheet Z (s (Z.proj y))) : ℝ) - ((sheet Z y) : ℝ)

private lemma chartCont (r : Regular deg Z) {U : Set X} (ho : IsOpen U)
    (s : X → Z.TotalSpace) (hs : ContinuousOn s U) (hp : ∀ a ∈ U, Z.proj (s a) = a)
    (y : Z.TotalSpace) (hy : Z.proj y ∈ U) : ContinuousAt (chart Z s) y := by
  obtain ⟨n,hn,_⟩ := r.principal (s (Z.proj y)) y (hp _ hy)
  obtain ⟨e,he,ep⟩ := r.cover.isLocalHomeomorph y
  have hc := (r.acts n).continuousAt.comp
    ((hs.continuousAt (ho.mem_nhds hy)).comp (r.cover.continuous.continuousAt (x := y)))
  have hn' : (RudolphSpace.deck Z n ∘ s ∘ Z.proj) y ∈ e.source := by
    change RudolphSpace.deck Z n (s (Z.proj y)) ∈ e.source
    rwa [hn]
  apply (continuousAt_const (y := -(n : ℝ))).congr
  filter_upwards [hc (e.open_source.mem_nhds hn'), e.open_source.mem_nhds he,
    r.cover.continuous.continuousAt (ho.mem_nhds hy)] with z hz hz' hu
  have hzv : RudolphSpace.deck Z n (s (Z.proj z)) = z := by
    apply e.injOn hz hz'
    rw [← ep]
    exact hp _ hu
  have hz2 : n + (sheet Z (s (Z.proj z))) = (sheet Z z) :=
    congrArg (fun a : Z.TotalSpace => (sheet Z a)) hzv
  change -(n : ℝ) = chart Z s z
  unfold chart
  rw [← hz2,Int.cast_add]
  ring

private lemma construct [T2Space X] [ParacompactSpace X] (r : Regular deg Z) :
    ∃ h, Continuous h ∧ Translates (RudolphSpace.deck Z) (AddMonoidHom.id ℤ) h := by
  choose U s ho hb hs hp using localSection r
  obtain ⟨f,hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho
    (fun a _ => mem_iUnion_of_mem a (hb a))
  let F := pull Z.proj r.cover.continuous f
  let u := fun i => chart Z (s i)
  refine ⟨fun y => ∑ᶠ i, F i y • u i y,F.continuous_finsum_smul ?_,?_⟩
  · intro i y hy
    apply chartCont r (ho i) (s i) (hs i) (hp i) y
    exact hf i (r.cover.continuous.closure_preimage_subset (Function.support (f i)) hy)
  intro n y
  have fin (z : Z.TotalSpace) :
      ∑ᶠ i, F i z • u i z = ∑ i ∈ f.finsupport (Z.proj z), f i (Z.proj z) • u i z :=
    (f.sum_finsupport_smul_eq_finsum (x₀ := Z.proj z) (fun i _ => u i z)).symm
  dsimp only
  rw [fin,fin]
  change ∑ i ∈ f.finsupport (Z.proj y), f i (Z.proj y) • u i (RudolphSpace.deck Z n y) =
    (∑ i ∈ f.finsupport (Z.proj y), f i (Z.proj y) • u i y) - (n : ℝ)
  have shift (i : X) : u i (RudolphSpace.deck Z n y) = u i y - (n : ℝ) := by
    change ((sheet Z (s i (Z.proj y))) : ℝ) - ((n + (sheet Z y) : ℤ) : ℝ) =
      ((sheet Z (s i (Z.proj y))) : ℝ) - ((sheet Z y) : ℝ) - n
    rw [Int.cast_add]
    ring
  simp only [shift,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    f.sum_finsupport (mem_univ (Z.proj y)),one_mul]

omit [TopologicalSpace G] in
private lemma finiteLevels (l : G →+ ℤ) [Finite l.ker] (a b : ℤ) :
    (l ⁻¹' Icc a b).Finite := by
  apply (finite_Icc a b).preimage'
  intro i _
  by_cases hh : (l ⁻¹' {i}).Nonempty
  · obtain ⟨u,hu⟩ := hh
    change l u = i at hu
    apply finite_coe_iff.mp
    apply Finite.of_injective (fun y : ↥(l ⁻¹' {i}) => (⟨y.val - u,by
      change l (y.val-u) = 0
      rw [map_sub,show l y.val = i from y.property,hu,sub_self]⟩ : l.ker))
    intro y z hy
    apply Subtype.ext
    exact sub_left_inj.mp (congrArg Subtype.val hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hh]
    exact finite_empty

private lemma strips [T2Space X] [ParacompactSpace X] (r : Regular π W)
    {l : G →+ ℤ} [Finite l.ker] {h : W.TotalSpace → ℝ} (hc : Continuous h)
    (ht : Translates (RudolphSpace.deck W) l h) : Strips W.proj h := by
  intro K hk a b
  let P (D : Set X) := ∃ L : Set W.TotalSpace, IsCompact L ∧
    ∀ y : W.TotalSpace, W.proj y ∈ D → h y ∈ Icc a b → y ∈ L
  suffices hP : P K by
    obtain ⟨L,hL,hh⟩ := hP
    exact hL.of_isClosed_subset ((hk.isClosed.preimage r.cover.continuous).inter
      (isClosed_Icc.preimage hc)) (fun y hy => hh y hy.1 hy.2)
  apply hk.induction_on (p := P)
  · exact ⟨∅,isCompact_empty,fun _ h0 => h0.elim⟩
  · rintro D E hde ⟨L,hL,f⟩
    exact ⟨L,hL,fun y hy => f y (hde hy)⟩
  · rintro D E ⟨L,hL,f⟩ ⟨M,hM,g⟩
    refine ⟨L ∪ M,hL.union hM,?_⟩
    rintro y (hy|hy) hval
    · exact Or.inl (f y hy hval)
    · exact Or.inr (g y hy hval)
  intro c _
  obtain ⟨U,s,ho,hu,hs,hp⟩ := localSection r c
  obtain ⟨D,hd,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hu)
  refine ⟨D ∩ K,mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨D,hd,Subset.rfl⟩,?_⟩
  let A := s '' (D ∩ K)
  have ha : IsCompact A := (hk.inter_left hcl).image_of_continuousOn
    (hs.mono (fun _ hy => hsub hy.1))
  obtain ⟨m,hm⟩ := (ha.image hc).bddBelow
  obtain ⟨M,hM⟩ := (ha.image hc).bddAbove
  let J := l ⁻¹' Icc ⌊m-b⌋ ⌈M-a⌉
  refine ⟨⋃ g ∈ J, RudolphSpace.deck W g '' A,
    (finiteLevels l _ _).isCompact_biUnion (fun g _ => ha.image (r.acts g)),?_⟩
  intro y hy hval
  let v := s (W.proj y)
  have hv : v ∈ A := ⟨W.proj y,hy,rfl⟩
  obtain ⟨g,hg,_⟩ := r.principal v y (hp _ (hsub hy.1))
  have eq := ht g v
  rw [hg] at eq
  have lo : m ≤ h v := hm ⟨v,hv,rfl⟩
  have hi : h v ≤ M := hM ⟨v,hv,rfl⟩
  have hj : g ∈ J := by
    refine ⟨(Int.cast_le (R := ℝ)).mp ((Int.floor_le _).trans ?_),
      (Int.cast_le (R := ℝ)).mp (le_trans ?_ (Int.le_ceil _))⟩
    · linarith only [lo,hval.2,eq]
    · linarith only [hi,hval.1,eq]
  exact mem_biUnion hj ⟨v,hv,hg⟩

private lemma cutLaw (r : Regular π W) {l : G →+ ℤ} (v : G) (hv : l v = 1)
    {h : W.TotalSpace → ℝ} (hc : Continuous h)
    (ht : Translates (RudolphSpace.deck W) l h) (hp : Strips W.proj h) : CutLaw W.proj h := by
  intro K hK
  let D := W.proj ⁻¹' K
  let q : D → ℝ := fun y => h y.val
  have hz : IsCompact (zeroSet q) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    have eq : Subtype.val '' (zeroSet q) = D ∩ h ⁻¹' Icc 0 0 := by
      ext y
      constructor
      · rintro ⟨z,hz,rfl⟩
        change h z.val = 0 at hz
        exact ⟨z.property, hz.ge, hz.le⟩
      · rintro ⟨hy,hl,hu⟩
        exact ⟨⟨y,hy⟩,le_antisymm hu hl,rfl⟩
    rw [eq]
    exact hp K hK 0 0
  refine ⟨hz,?_⟩
  intro k _ S A _
  let d : D ≃ₜ D := {
    toFun := fun y => ⟨RudolphSpace.deck W v y.val,y.property⟩
    invFun := fun y => ⟨RudolphSpace.deck W (-v) y.val,y.property⟩
    continuous_toFun := ((r.acts v).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((r.acts (-v)).comp continuous_subtype_val).subtype_mk _
    left_inv := by
      rintro ⟨⟨a,g⟩,_⟩
      change G at g
      apply Subtype.ext
      exact congrArg (fun u : G => (⟨a,u⟩ : W.TotalSpace)) (neg_add_cancel_left v g)
    right_inv := by
      rintro ⟨⟨a,g⟩,_⟩
      change G at g
      apply Subtype.ext
      exact congrArg (fun u : G => (⟨a,u⟩ : W.TotalSpace)) (add_neg_cancel_left v g) }
  apply RudolphStep.detect k D A d (fun _ => Iff.rfl) q (hc.comp continuous_subtype_val) hz
  intro y
  change h (RudolphSpace.deck W v y.val) = h y.val - 1
  rw [ht v,hv,Int.cast_one]

theorem assemble [T2Space X] [ParacompactSpace X] (r : Regular π W)
    {l : G →+ ℤ} [Finite l.ker] (v : G) (hv : l v = 1)
    {h : W.TotalSpace → ℝ} (hc : Continuous h) (ht : Translates (RudolphSpace.deck W) l h) :
    Good W l h := by
  have hp := strips r hc ht
  exact ⟨hc,ht,hp,cutLaw r v hv hc ht hp⟩

theorem cyclic : CyclicHeight_Stmt := by
  intro X _ _ _ x deg Z r
  obtain ⟨h,hc,ht⟩ := construct r
  let _ : Finite (AddMonoidHom.id ℤ).ker := by
    apply finite_coe_iff.mpr
    exact (finite_singleton (0 : ℤ)).subset (fun _ ha => ha)
  exact ⟨h,assemble r 1 rfl hc ht⟩

theorem pullback : Pullback_Stmt := by
  intro X _ _ _ x deg t m Z h hh E V _ _ _ _ R U a B H
  let _ := H.add
  let _ := H.top
  let _ : Finite H.l.ker := Finite.of_equiv (E × V) H.e.symm
  let f := RudolphTower.forget Z H.W H.l
  have hc : Continuous (h ∘ f) := hh.1.comp H.further.continuous
  have ht : Translates (RudolphSpace.deck H.W) H.l (h ∘ f) := by
    intro g y
    have eq : f (RudolphSpace.deck H.W g y) = RudolphSpace.deck Z (H.l g) (f y) := by
      rcases y with ⟨b,u⟩
      change H.group at u
      exact congrArg (fun i : ℤ => (⟨b,i⟩ : Z.TotalSpace)) (map_add H.l g u)
    rw [Function.comp_apply,eq]
    exact hh.2.1 (H.l g) (f y)
  exact assemble H.reg (H.π t) ((H.over t).trans m.one) hc ht

end
end Frontier.RudolphHeight
