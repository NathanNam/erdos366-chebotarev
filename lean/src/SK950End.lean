import SK949End
import SK943End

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


open Finset Real Sensor Profile Asymptotic ScaledModel ProbeCalculus.World
attribute [local instance] Cone.costs
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ} (c : Cut)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000

theorem ranked950 [WindowLaws L] [Bose] (base : Read L.series A)
    (z : Fin (N+1) → D → ∀ j, X j → L.R j)
    (x : Fin N → D → ∀ j, X j → L.R j)
    (hz : ∀ k i, ∀ᶠ j in L.U, (A j).Typed c.I (z k i j))
    (hx : ∀ k i, ∀ᶠ j in L.U, (A j).Typed c.I (x k i j))
    (l w : Fin (N+1) → D → ℝ) (h : Fin N → D → ℝ)
    (a : Fin (N+1) → ℝ) (R r₀ H : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ)) (hr : 0 < R)
    (h₀ : 0 < r₀) (ha : ∀ j, 0 ≤ a j) (hl : ∀ j i, r₀ ≤ l j i)
    (hw₀ : ∀ i, 0 ≤ w 0 i) (hp : ∀ k : Fin N, ∀ i, R < w k.succ i)
    (hw : ∀ k : Fin N, ∀ i j, l k.succ i < l k.succ j →
      w k.succ i + R * ((Fintype.card D : ℝ) + 1) ≤ w k.succ j)
    (M : Fin N → L.I → Matrix D D L.B)
    (hm : ∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m)))
    (he : ∀ k : Fin N, ∀ᶠ j in L.U, ∀ t s, z k.castSucc t j s = x k t j s +
      ∑ i, L.red j (M k j.1 t i) * z k.succ i j s)
    (ht : demand944 c A (z (Fin.last N)) (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base)
    (hs : ∀ k : Fin N, demand944 c A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) (w k.succ)
        R r₀ (a k.castSucc) (a k.succ)) ≤ base) :
    (base ⊔ demand944 c A (z 0)
      (fun i r => max 0 (rise 0 H (Set.Ici r₀) r - w 0 i/r))).UB base
      (∑ k, fee945 L c (lower949 l w h a R r₀ k) (target949 l a R r₀ H k) (w k)) := by
  obtain ⟨hG,hF,hb⟩ := profiles949 l w h a R r₀ H hr h₀ ha hl
  have hw' (k : Fin (N+1)) (i) : 0 ≤ w k i := by
    cases k using Fin.cases with
    | zero => exact hw₀ i
    | succ k => exact (hr.trans (hp k i)).le
  refine bill948 c A base z hz (lower949 l w h a R r₀) (target949 l a R r₀ H) w
    hG hF hw' ?_ ?_
  · rw [lower949,Fin.lastCases_last]
    exact ht
  intro k
  have hk := feed947 c A (z k.succ) base (z k.castSucc) (x k) (hz _) (hz _) (hx _)
    (l k.castSucc) (l k.succ) (h k) (w k.succ) R r₀ (a k.castSucc) (a k.succ)
    (hi k) hr h₀ (ha _) (hl _) (hp k) (hw k) (M k) (hm k) (he k)
    (lower949 l w h a R r₀ k.succ) (hG _) (hb _) (hs k)
  simp only [lower949,Fin.lastCases_castSucc,target949,Fin.cases_succ] at hk ⊢
  exact hk

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.ranked950
