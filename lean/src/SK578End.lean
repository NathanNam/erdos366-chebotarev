import SK577End
import SK548End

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
variable {K X J I D : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X} {N : ℕ}
  [Fintype X] [Nonempty X] [Fintype J] [Fintype I] [Fintype D]
  (P : WindowPrice.Mux K A J D N) (d : PairData181)
  (p : InfinitePlace K → (Fin 2 × I) ≃ D)
  (q : InfinitePlace K → I → Fin 2 → Fin (N+1) → ℚ) (u : InfinitePlace K → Fin N → ℚ)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
local notation "ν[" a "]" => Var (P.Assign a) P.Term
set_option maxHeartbeats 9800000
set_option maxRecDepth 29000

open Finset

variable (hq : ∀ v k i j, 0 < q v k i j) (hu : ∀ v j, |u v j| < 1)
local notation "W[" v "]" => (fun k => frame465 (q v k) (u v) Ω (hq v k) (hu v))
local notation "R[" v "]" => (fun (i : Fin 2 × I) j => (q v (Prod.snd i) (Prod.fst i) j:ℝ))
local notation "T[" v "]" => (fun j => (height465 (u v j):ℝ))

local notation "L[" v "]" => shuffle565 P (p v)
local notation "A[" v "," k "]" => sub521 L[v] k
local notation "C[" v "," a "]" => center535 L[v] a

open Asymptotic WindowPrice
attribute [local instance] bose


omit [IsGalois ℚ K] [Nonempty X] [Fintype D] in
theorem error578 (κ α : ℝ) {gap : ℝ} (hD : 0 < gap) :
    ∃ e : ℝ, 0 < e ∧ principal577 P p q u κ α e e + 2*e ≤
      principal577 P p q u κ α 0 0 + gap := by
  let f := fun e : ℝ => principal577 P p q u κ α e e + 2*e
  have hc : Continuous f := by
    simp only [f,principal577,expect_eq_sum_div_card]
    fun_prop
  have h : f 0 < principal577 P p q u κ α 0 0 + gap := by
    simp only [f,mul_zero,add_zero]
    exact lt_add_of_pos_right _ hD
  obtain ⟨e,he,hp⟩ := (((hc.continuousAt.tendsto.eventually (gt_mem_nhds h)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  exact ⟨e,hp,he.le⟩

include hq hu in
theorem paired578 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ) (α : ℝ)
    (hp : ∀ v s, (Mux.win L[v] (partner536 s)).cut.I ≤ (Mux.win L[v] s).cut.J)
    (hs : ∀ v s, Mux.start L[v] s < Mux.start L[v] (partner536 s) + 1) (hd : ∀ s, (P.win s).d = 1) :
    (∑ v ∈ V, v.place.weight * (P.cost (Z.coldLab v₀) 0 -
      Z.mean v κ (fun z => P.cost (Z.thermalLab hk z) 0))) ≤
      principal577 P p q u κ α 0 0 + κ * ∑ i, P.weight i * lossRate α := by
  refine window298 P d Z v₀ V hk hd _ ?_
  intro gap hD
  obtain ⟨e,he,hbudget⟩ := error578 P p q u κ α hD
  obtain ⟨M,hM⟩ := (actual573 P d p q u hq hu κ α (fun v k s => hp v (s,k)) (fun v k s => hd (p v (s,k))) he he).exists
  filter_upwards [hM, combine577 P d p q u hq hu Z v₀ κ M α e e he hp hs hd] with H hH hpay
  obtain ⟨n,hn⟩ := hH.exists
  let L := fun η b => total573 P p q u b e e κ (change573 P d p q u hq hu H M κ α η n b)
  refine ⟨α,principal577 P p q u κ α e e + 2*e,L,?_,fun η _ => hpay n η,?_⟩
  · linarith only [hbudget]
  · intro η hη b hb
    obtain ⟨t,ht⟩ := (hn b hb η hη.le).exists
    exact ⟨some t,ht⟩



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.error578
#print axioms Erdos366.Skeleton.Neutral.paired578
