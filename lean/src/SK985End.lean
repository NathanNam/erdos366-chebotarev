import SK981End
import SK983End
import SK984End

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
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


theorem power985 [WindowLaws L] [Bose] {J : Type} [Fintype J]
    (f₀ : Fin N → D → ∀ j, X j → L.B)
    (n₀ : Fin (N+1) → D → ∀ j, X j → L.B)
    (y₀ : Fin N → D → J → ∀ j, X j → L.B)
    (f : Fin N → D → ∀ j, X j → L.R j)
    (n : Fin (N+1) → D → ∀ j, X j → L.R j)
    (y : Fin N → D → J → ∀ j, X j → L.R j)
    (hf : ∀ k i, lifts982 I A (f₀ k i) (f k i))
    (hn : ∀ k i, lifts982 I A (n₀ k i) (n k i))
    (hy : ∀ k i s, lifts982 I A (y₀ k i s) (y k i s))
    (e : Fin N → D → J → L.I → L.B) (M : Fin N → L.I → Matrix D D L.B)
    (w : Fin (N+1) → D → ℝ) {R d : ℝ} (H : ℝ)
    (hr : 0 < R) (hd : 0 < d) (h₀ : ∀ i, 0 < w 0 i)
    (hw : ∀ k : Fin N, ∀ i, R < w k.succ i)
    (he : ∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(d/L.b m)))
    (hm : ∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m)))
    (u : D → L.I → L.B)
    (hu : ∀ i, ∀ᶠ m in L.u, (L.lab m).av (u i m) = exp (-(w 0 i/L.b m))) :
    let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
    let z := chain975 x (n (Fin.last N)) M
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    (demand944 (Cut.full I) A (z 0) (fun i r => max 0 (H - w 0 i/r))).Realizes
      (fun j => ∑ i, (Leg.power (L.series.lab j) (fun s => u i j.1 * z₀ 0 i j s)).atSite (up H)) := by
  intro x z x₀ z₀
  have hx : ∀ k i, lifts982 I A (x₀ k i) (x k i) := fun k =>
    inputLift984 I A (f₀ k) (n₀ k.castSucc) (e k) (y₀ k) (f k) (n k.castSucc) (y k)
      (hf k) (hn _) (hy k) hd (he k)
  have hl := lifted983 I A x₀ (n₀ (Fin.last N)) M x (n (Fin.last N))
    hx (hn _) (matrix983 M (fun k : Fin N => w k.succ) hr hw hm)
  exact powers981 I A H (w 0) h₀ u hu (z₀ 0) (z 0) (hl 0)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.power985
