import SK478End

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


open Gauss PowerPrice OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Erdos366.Prices.Cut Erdos366.Prices.LocalCost Erdos366.Prices.Other
open scoped BigOperators
attribute [local instance] Cone.costs
variable {K X J : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J]
  (P : WindowPrice.Mux K A J (Fin 2) N) (d : PairData181)
  (q : Fin 2 → Fin (N+1) → ℚ) (u : Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
local notation "R₀" => (fun i j => (q i j:ℝ))
local notation "T₀" => (fun j => (height465 (u j):ℝ))
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (hq : ∀ i j, 0 < q i j) (hu : ∀ j, |u j| < 1)
local notation "W₀" => frame465 q u Ω hq hu

open Asymptotic WindowPrice Finset

omit [IsGalois ℚ K] [Nonempty X] in
theorem error479 (κ α : ℝ) {D : ℝ} (hD : 0 < D) :
    ∃ e : ℝ, 0 < e ∧ principal478 P q u κ α e e + 2*e ≤
      principal478 P q u κ α 0 0 + D := by
  let f := fun e : ℝ => principal478 P q u κ α e e + 2*e
  have hc : Continuous f := by
    unfold f principal478
    fun_prop
  have h : f 0 < principal478 P q u κ α 0 0 + D := by
    simp only [f,mul_zero,add_zero]
    exact lt_add_of_pos_right _ hD
  obtain ⟨e,he,hp⟩ := (((hc.continuousAt.tendsto.eventually (gt_mem_nhds h)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  exact ⟨e,hp,he.le⟩

include hq hu in
theorem paired479 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ s, (P.win (partner431 s)).cut.I ≤ (P.win s).cut.J)
    (hs : ∀ s, P.start s < P.start (partner431 s) + 1) (hd : ∀ s, (P.win s).d = 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      principal478 P q u κ α 0 0 + κ * ∑ i, P.weight i * lossRate α := by
  refine window298 P d Z v₀ V hk hd _ ?_
  intro D hD
  obtain ⟨e,he,hbudget⟩ := error479 P q u κ α hD
  obtain ⟨M,hM⟩ := (actual477 P d q u hq hu κ α hp hd he he).exists
  filter_upwards [hM, combine478 P d q u hq hu Z v₀ κ M α e e he hp hs hd] with H hH hpay
  obtain ⟨n,hn⟩ := hH.exists
  let L := fun η b => total476 P q u b e e κ (change477 P d q u hq hu H M κ α η n b)
  refine ⟨α,principal478 P q u κ α e e + 2*e,L,?_,fun η _ => hpay n η,?_⟩
  · linarith only [hbudget]
  · intro η hη b hb
    obtain ⟨t,ht⟩ := (hn b hb η hη.le).exists
    exact ⟨some t,ht⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.error479
#print axioms Erdos366.Skeleton.Neutral.paired479
