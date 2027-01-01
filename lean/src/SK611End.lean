import SK607End
import SK609End
import SK610End
import SK584End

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
variable {K X I : Type} [Field K] [NumberField K] [IsGalois ℚ K] {A : Env X}
  [Fintype I] [Fintype X] [Nonempty X]
  (P : WindowPrice.Mux K A Unit (Fin 2 × I) 1) (d : PairData181)
local notation "Ω" => AlgebraicClosure K
local notation "ι₀" => algebraMap K Ω
local notation "S₀" => system196 d ι₀ (embedding196 K)
open scoped ComplexConjugate
open WindowPrice

open Erdos366.PacketCosts WindowPrice.Pool Mean
set_option maxHeartbeats 4500000

open Finset


variable (a : I)
local notation "A[" k "]" => sub521 P k
local notation "r₀" => Sensor.ratio (P.base (0,a))
local notation "D[" g "," n "]" => diagonal555 P (0,a) g n
variable (p : InfinitePlace K → Fin 2 → Equiv.Perm I)
local notation "L[" v "]" => shuffle565 P (turn580 (p v))
local notation "M[" v "," g "," n "]" => shuffle565 D[g,n] (turn580 (p v))

theorem paid611 (Z : Gauss.Zoom S₀) (v₀ : FinPlace K)
    (V : Finset (FinPlace K)) {κ : ℝ} (hk : 0 < κ)
    (hp : ∀ v s, (Mux.win L[v] (partner536 s)).cut.I ≤ (Mux.win L[v] s).cut.J)
    (hwt : ∀ v i, P.weight (turn580 (p v) i) = P.weight i)
    (hd : ∀ s, (P.win s).d = 1)
    (hc : ∀ (φ : K →+* ℂ) k x, φ ((Mux.win L[InfinitePlace.mk φ] (1,k)).x x : K) = conj (φ ((Mux.win L[InfinitePlace.mk φ] (0,k)).x x : K)))
    (hr : ∀ i, Sensor.ratio (P.base i) = r₀)
    (hpw : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ i, P.weight (i,k) = c * P.weight (i,a))
    (y : I → ℝ) (hy : ∀ k, 1 ≤ y k)
    (hfix : ∀ v i k, y (p v i k) = y k)
    (hroom : ∀ k, 1-r₀ ≤ 3*r₀*y k)
    (hcap : ∀ i, ∑ k, P.weight (i,k) * (moment508 A[k] i / (y k)^2) ≤
      ∑ k, P.weight (i,k))
    (hw : Z.WindowProtocol) (sys : WindowPrice.System K)
    (hrep : Represents sys (Z.coldLab v₀)) (hwarm : sys.W = (realFrame Z v₀).W)
    (T : Test K A) (ht : P.Match181 T) :
    ∑ v ∈ V, v.place.weight * (sys.C.cost T - (sys.W v κ).cost T) ≤
      κ * total609 P a y := by
  let G := total609 P a y
  have main := endpoint389 Z v₀ T T V hk sys hrep hwarm (c:=κ*G)
    (Sensor.ratio_pos (P.base (0,a))) (P.base (0,a)) (P.base (0,a))
    (side557 P 0) (side557 P 1) κ
  rw [sub_self,zero_add] at main
  refine main (Filter.Eventually.frequently (Filter.Eventually.of_forall ?_))
  intro n g
  let S := ∑ j : Fin (n+1), r₀^j.val
  have hs : (∑ i, (g*factors388 (Sensor.ratio_pos (P.base (0,a))) n i).val) = g.val * S := by
    rw [show S = ∑ j : Fin (n+1), r₀^j.val from rfl,Finset.mul_sum]
    rfl
  rw [hs]
  refine fade510 (w:=side557 P 0) (v:=side557 P 1) fun α => ?_
  change (∑ j, (zoom555 P (0,a) g n j).val *
    gap389 Z v₀ T T V hk (zoom555 P (0,a) g n j)) ≤ _
  rw [gaps555 Z v₀ P hw ht (0,a) g n hr V hk]
  have he := mixed607 D[g,n] d (fun k _ => y k) p Z v₀ V hk α hp
    (fun _ _ => lt_add_one _) hd (fun _ _ _ => rfl) hc (fun k _ => hy k)
    (fun v i k => funext fun _ => hfix v i k) (steps610 P a p hr g n y hroom)
    (moments609 P a hr g n y hcap) a (pulse610 P a p hwt hr hpw g n y)
  refine he.trans_eq ?_
  have hchain (v : InfinitePlace K) (k : I) :
      chain507 (sub521 M[v,g,n] k) (fun _ => y k) True α =
      chain507 (sub521 D[g,n] k) (fun _ => y k) True α :=
    (scale582 (p v) True P a g n (hwt v) hr (y k) α k).2
  simp only [hchain,sum609 P a hr,Fintype.expect_const]
  all_goals rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.paid611
