import SK985End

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
variable {K D : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype D]
    {κ : ℝ} {L : ScaledModel v κ}
    {X : L.ι → Type} (I : Sector) (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
theorem integral993 {J : Type} [Fintype J]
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
    (w : Fin (N+1) → D → ℝ) {R d : ℝ}
    (hr : 0 < R) (hd : 0 < d) (h₀ : ∀ i, 0 < w 0 i)
    (hw : ∀ k : Fin N, ∀ i, R < w k.succ i)
    (he : ∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(d/L.b m)))
    (hm : ∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 (w k.succ) R t i/L.b m)))
    (u : D → L.I → L.B)
    (hu : ∀ i, ∀ᶠ m in L.u, (L.lab m).av (u i m) = exp (-(w 0 i/L.b m))) :
    let x₀ := fun k : Fin N => rawInput984 (f₀ k) (n₀ k.castSucc) (e k) (y₀ k)
    let z₀ := raw983 x₀ (n₀ (Fin.last N)) M
    ∀ᶠ j : L.ι in L.U, ∀ i s, (L.series.lab j).av (u i j.1 * z₀ 0 i j s) ≤ 1 := by
  intro x₀ z₀
  let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
  have hx : ∀ k i, lifts982 I A (x₀ k i) (x k i) := fun k =>
    inputLift984 I A (f₀ k) (n₀ k.castSucc) (e k) (y₀ k) (f k) (n k.castSucc) (y k)
      (hf k) (hn _) (hy k) hd (he k)
  have hl := lifted983 I A x₀ (n₀ (Fin.last N)) M x (n (Fin.last N))
    hx (hn _) (matrix983 M (fun k : Fin N => w k.succ) hr hw hm)
  refine eventually_all.mpr fun i => ?_
  have hs : ∀ᶠ j : L.ι in L.U, (L.lab j.1).av (u i j.1) ≤ 1 := by
    rw [L.eventually_iff]
    filter_upwards [hu i] with m hm
    exact .of_forall fun _ => hm.le.trans (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_pos (h₀ i) (L.b_pos m)).le))
  have he := hl 0 i
  unfold lifts982 at he
  filter_upwards [hs,he] with j hp ht s
  change (L.lab j.1).av (u i j.1 * z₀ 0 i j s) ≤ 1
  rw [map_mul]
  have h₁ : (L.lab j.1).av (z₀ 0 i j s) ≤ 1 :=
    (L.lab j.1).av_le_one ((L.lab j.1).S_le_O _ (ht.2 s).1)
  exact (mul_le_of_le_one_left ((L.lab j.1).av.nonneg _) hp).trans h₁

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.integral993
