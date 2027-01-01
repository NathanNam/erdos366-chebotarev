import SK979End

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


omit [Fintype D] in
theorem invariant980 (t θ F S : ℝ) (u : Fin N → D → ℝ) (i : D)
    (d : Fin (N+1) → ℝ) :
    baseline952 (S^2-t+θ)
      (fun k => height961 (fun j i => u j i + (θ-t)) (bed967 θ S F) k i) d =
    baseline952 (S^2) (fun k => height961 u (clock967 t S) k i) d := by
  have e (k : Fin (N+1)) :
      S^2-t+θ - height961 (fun j i => u j i + (θ-t)) (bed967 θ S F) k i =
      S^2 - height961 u (clock967 t S) k i := by
    unfold height961
    cases k using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last,Fin.lastCases_last,bed967,ite_eq_left rfl,clock967,clock967]
      ring
    | cast k =>
      rw [Fin.lastCases_castSucc,Fin.lastCases_castSucc]
      ring
  funext r
  simp only [baseline952,e]

theorem normalized980 [WindowLaws L] [Bose]
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c) (hC : 0 ≤ C)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ t : ℝ, t ≤ C*S →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ u : Fin N → D → ℝ, (∀ k i, |u k i - clock967 t S k.castSucc| ≤ α) →
    let θ := (N:ℝ)*S + F
    let H := S^2-t+θ
    let h := fun (k : Fin N) (i : D) => u k i + (θ-t)
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) t S (S^2)
    ∀ (J : Type) [Fintype J] (base : Read L.series A)
      (f : Fin N → D → ∀ j, X j → L.R j)
      (n : Fin (N+1) → D → ∀ j, X j → L.R j)
      (y : Fin N → D → J → ∀ j, X j → L.R j)
      (e : Fin N → D → J → L.I → L.B),
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (f k i j)) →
    (∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (n k i j)) →
    (∀ k i s, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (y k i s j)) →
    (∀ k i, ∀ᶠ m in L.u, ∀ s, (L.lab m).av (e k i s m) ≤ exp (-(c*S/L.b m))) →
    (∀ (k : Fin N) i, Read.tap (up (clock967 θ S k.castSucc - α)) (f k i) ≤ base) →
    (∀ k i, Read.tap (up (height961 h a k i)) (n k i) ≤ base) →
    (∀ (k : Fin N) i s, Read.tap (up (clock967 θ S k.castSucc - α)) (y k i s) ≤ base) →
    (∀ k, demand944 (Cut.full I) A (f k)
      (fun i => rise 0 (h k i) (Set.Ico (l k.castSucc i) (l k.succ i))) ≤ base) →
    ∀ M : Fin N → L.I → Matrix D D L.B,
    (∀ k, ∀ᶠ m in L.u, ∀ t i, (L.lab m).av (M k m t i) ≤
      exp (-(safe936 ((coeff962 l δ T) k.succ) R t i/L.b m))) →
    let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
    let z := chain975 x (n (Fin.last N)) M
    (base ⊔ demand944 (Cut.full I) A (z 0)
      (fun i r => max 0 (H - coeff962 l δ T 0 i/r))).UB base
      (Asymptotic.const L.U (I.mass * (Fintype.card D *
        ((2:ℝ) * ((N+1:ℕ):ℝ) * (4*(4*B)^2/S)) - ∑ k, ∑ i, δ k i/l k i)) +
      ∑ i, toll L I (baseline952 (S^2) (fun k => height961 u (clock967 t S) k i) (fun k => T k*l k i))) := by
  intro F B
  have hf : 0 ≤ F := (margins977 ha hr h₀ (Fintype.card D)).1
  filter_upwards [eventually_ge_atTop (1:ℝ),
    perturbed979 I A l R r₀ α c (C+N+F) hi hr h₀ ha hc horder hl] with
      S hs hp t ht δ hd u hu θ H h a T
  obtain ⟨hθ,hH,hsame,hD⟩ := shift969 hf hC hs ht N
  have hh (k : Fin N) (i : D) : |h k i - clock967 θ S k.castSucc| ≤ α := by
    rw [show clock967 θ S k.castSucc = clock967 t S k.castSucc + (θ-t) from hsame _]
    dsimp only [h]
    rw [add_sub_add_right_eq_sub]
    exact hu k i
  have hprice := hp θ H le_rfl hθ hH δ hd h hh
  have he : drop967 (N:=N) θ S H = T := funext hD
  have hb (i : D) : baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i) =
      baseline952 (S^2) (fun k => height961 u (clock967 t S) k i) (fun k => T k*l k i) :=
    invariant980 t θ F S u i _
  dsimp only at hprice
  dsimp only [a,F] at hb
  simp only [he,hb] at hprice
  exact hprice

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.invariant980
#print axioms Erdos366.Skeleton.Neutral.normalized980
