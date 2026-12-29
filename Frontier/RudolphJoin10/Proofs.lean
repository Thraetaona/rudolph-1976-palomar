module

public import Frontier.RudolphJoin10.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphJoin10
open Frontier.RudolphAction9 (Acts)

theorem join : Join_Stmt := by
  intro J _ _ X _ _ _ Y _ _ _ e F w bij cover inv
  let v := Equiv.ofBijective _ bij
  have ct : Continuous v := continuous_sigma_iff.mpr fun j => (e j).continuous
  let H : (Σ j, X j) ≃ₜ Y := ct.homeoOfEquivCompactToT2
  let P : C((Σ j, X j),R) :=
    ⟨fun a => F a.1 a.2,continuous_sigma_iff.mpr fun j => (F j).continuous⟩
  let G : C(Y,R) := ⟨P ∘ H.symm,P.continuous.comp H.symm.continuous⟩
  have eq (j x) : G (e j x) = F j x := by
    change P (H.symm (H ⟨j,x⟩)) = P ⟨j,x⟩
    rw [H.symm_apply_apply]
  refine ⟨G,⟨?_,?_,?_,?_⟩,eq⟩
  · intro z
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨x,hx⟩ := (cover j).1 z
    exact ⟨e j x,(eq j x).trans hx⟩
  · intro z
    apply (finite_iUnion fun j => ((cover j).2.1 z).image (e j)).subset
    intro y hy
    obtain ⟨⟨j,x⟩,rfl⟩ := bij.2 y
    exact mem_iUnion.mpr ⟨j,x,(eq j x).symm.trans hy,rfl⟩
  · apply IsCoveringMapOn.of_isLocalHomeomorphOn G.continuous
    apply IsLocalHomeomorphOn.mk
    intro y hy
    obtain ⟨⟨j,x⟩,rfl⟩ := bij.2 y
    change G (e j x) ∈ ordinary at hy
    rw [eq] at hy
    have h : IsOpenEmbedding (e j) := H.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk
    let _ : Nonempty (X j) := ⟨x⟩
    let i := h.toOpenPartialHomeomorph _
    have all (u) : u ∈ i.source := Set.mem_univ _
    obtain ⟨d,dx,hd⟩ := (cover j).2.2.1.isLocalHomeomorphOn x hy
    refine ⟨i.symm.trans d,⟨i.map_source (all x),?_⟩,?_⟩
    · change i.symm (i x) ∈ d.source
      rwa [i.left_inv (all x)]
    intro z hz
    have im : z ∈ i.target := hz.1
    have key : e j (i.symm z) = z := i.right_inv im
    exact (congrArg G key).symm.trans ((eq j (i.symm z)).trans (congrFun hd _))
  intro y
  obtain ⟨⟨j,x⟩,rfl⟩ := bij.2 y
  obtain ⟨k,u,he,hf⟩ := inv j x
  change G (w (e j x)) = G (e j x)
  rw [he,eq,hf,eq]

theorem germ : Germ_Stmt := by
  rintro X Y _ _ e F G j k c eq dk ⟨hz,n,a,ε,hn,ha,he,h⟩
  refine ⟨?_,n,a,ε,hn,ha,he,?_⟩
  · rw [← dk,eq,hz]
  intro z ne small
  rw [← dk,eq,h z ne small]

theorem terminal : Terminal_Stmt := by
  intro Y _ _ S A _ B m l δ t g u hm G inc inj rim act fix
  have mem (j z) : l j z ∈ S := by
    let y (i : Fin m) : ℂ := i.val
    have iy : Function.Injective y := fun _ _ e => Fin.ext (Nat.cast_injective e)
    obtain ⟨_,_,_,edge',_⟩ := G y iy
    obtain ⟨x,hx,_⟩ := edge' j z
    exact hx ▸ x.property
  let γ (j : Fin m) : C(Circle,↥S) :=
    ⟨fun z => ⟨l j z,mem j z⟩,(l j).continuous.subtype_mk _⟩
  have edge (j z) : Set.inclusion inc (γ j z) = δ (t j) z :=
    Subtype.ext (rim j z).symm
  let E : Space γ → Space δ := fun x =>
    Sum.elim (fun s => base δ (Set.inclusion inc s))
      (fun p => disk δ (t p.1) p.2) x.val
  have fillEq (j z) : E (fill γ j z) = fill δ (t j) z := by
    by_cases hz : ‖z.val‖ < 1
    · let w : Core := ⟨z.val,hz⟩
      change E (fill γ j (includeCore w)) = fill δ (t j) (includeCore w)
      rw [fillCore,fillCore]
      rfl
    let w := polar z hz
    change E (fill γ j (RudolphCaps5Glue.edge w)) =
      fill δ (t j) (RudolphCaps5Glue.edge w)
    rw [fillEdge,fillEdge,← edge]
    rfl
  have ct : Continuous E := by
    rw [(quotient γ).continuous_iff,continuous_sum_dom]
    refine ⟨(closes δ).continuous.comp (continuous_inclusion inc),continuous_sigma_iff.mpr ?_⟩
    intro j
    change Continuous fun z => E (fill γ j z)
    simp only [fillEq]
    exact cont δ _
  obtain ⟨F,cover,germs⟩ := RudolphAngle10A.cap (γ := γ) hm G (fun _ _ => rfl)
  refine ⟨γ,⟨E,ct⟩,F,fun _ _ => rfl,?_,fun _ => rfl,fun _ _ => rfl,?_,cover,germs⟩
  · rintro ⟨a|⟨j,z⟩⟩ ⟨b|⟨k,w⟩⟩ h
    · have e : Set.inclusion inc a = Set.inclusion inc b := (closes δ).injective h
      rw [Set.inclusion_injective inc e]
    · cases h
    · cases h
    obtain ⟨hj,hz⟩ := inject (γ := δ) (b := t j) (c := t k) (z := z) (w := w) h
    rw [inj hj,hz]
  rintro ⟨a|⟨j,z⟩⟩
  · obtain ⟨b,hb,hv⟩ := act.1 (Set.inclusion inc a)
    have e : b = Set.inclusion inc a := Subtype.ext (hv.trans (fix _ a.property))
    rw [e] at hb
    exact hb
  have law (v : Circle) : g (δ (t j) v).val = (δ (t j) (1*v)).val := by
    rw [one_mul,rim,fix _ (mem _ _)]
  have rz : rotate 1 z = z := Subtype.ext (by simp [rotate])
  exact (act.2 (t j) (t j) 1 law z).trans (congrArg _ rz)

end Frontier.RudolphJoin10
end
