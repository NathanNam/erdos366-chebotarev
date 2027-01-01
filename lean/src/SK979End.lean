import SK970End
import SK975End
import SK978End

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


theorem perturbed979 [WindowLaws L] [Bose]
    (l : Fin (N+1) → D → ℝ) (R r₀ α c C : ℝ)
    (hi : ∀ k : Fin N, Function.Injective (l k.succ))
    (hr : 0 < R) (h₀ : 0 < r₀) (ha : 0 ≤ α) (hc : 0 < c)
    (horder : ∀ i, StrictMono fun k => l k i) (hl : ∀ k i, 2*r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    let B := width977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop,
    ∀ θ H : ℝ, (N:ℝ)*S + F ≤ θ → θ ≤ C*S → S^2 - C*S ≤ H →
    ∀ δ : Fin (N+1) → D → ℝ, (∀ k i, |δ k i| ≤ α) →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
    let T := drop967 (N:=N) θ S H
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
      ∑ i, toll L I (baseline952 H (fun k => height961 h a k i) (fun k => T k*l k i))) := by
  intro F B
  obtain ⟨hf,hb,hB,hR,hα⟩ := margins977 ha hr h₀ (Fintype.card D)
  have hbr : F ≤ B := (le_add_of_nonneg_right ha).trans hb
  have hl' (k i) : r₀ ≤ l k i := (show r₀ ≤ 2*r₀ by linarith only [h₀]).trans (hl k i)
  filter_upwards [cascade970 I A l R r₀ F B C hi hr h₀ hf hbr hB hR horder hl,
    supplies978 I A l R r₀ α c hr h₀ ha hc hl'] with
    S hprice hsup θ H ht hθ hH δ hd h hh a T J inst base f n y e hf' hn hy he
      hft hnt hyt hw M hm x z
  obtain ⟨htail,hlive⟩ := hsup θ ht h hh J base f n y e hf' hn hy he hft hnt hyt hw
  have hx : ∀ k i, ∀ᶠ j in L.U, (A j).Typed (Cut.full I).I (x k i j) :=
    fun k => typed976 (Cut.full I) A (f k) (n k.castSucc) (e k) (y k) (hf' k) (hn _) (hy k)
  have htop (k : Fin N) (i : D) : h k i ≤ clock967 θ S k.castSucc + (B-F) := by
    change F + α ≤ B at hb
    linarith only [hb,(abs_le.mp (hh k i)).2]
  refine hprice θ H ht hθ hH δ (fun k i => (hd k i).trans hα) h htop base z x M
    (typed975 (Cut.full I) A x (n (Fin.last N)) M hx (hn _)) hx hm
    (fun k => .of_forall fun j t s => recurse975 x (n (Fin.last N)) M k j t s)
    ?_ (fun k => hlive k _)
  dsimp only [z]
  rw [terminal975]
  exact htail

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.perturbed979
