import SK976End
import SK977End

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


theorem supplies978 [WindowLaws L]
    (l : Fin (N+1) → D → ℝ) (R r₀ α c : ℝ) (hr : 0 < R) (h₀ : 0 < r₀)
    (ha : 0 ≤ α) (hc : 0 < c) (hl : ∀ k i, r₀ ≤ l k i) :
    let F := reserve977 α R r₀ (Fintype.card D)
    ∀ᶠ S : ℝ in atTop, ∀ θ : ℝ, (N:ℝ)*S+F ≤ θ →
    ∀ h : Fin N → D → ℝ, (∀ k i, |h k i - clock967 θ S k.castSucc| ≤ α) →
    let a := bed967 (N:=N) θ S F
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
    let x := fun k : Fin N => input976 (f k) (n k.castSucc) (e k) (y k)
    (demand944 (Cut.full I) A (n (Fin.last N))
      (fun _ => rise 0 (a (Fin.last N)) (Set.Ici r₀)) ≤ base) ∧
    (∀ k : Fin N, ∀ w : D → ℝ, demand944 (Cut.full I) A (x k)
      (supplied939 (l k.castSucc) (l k.succ) (h k) w R r₀ (a k.castSucc) (a k.succ)) ≤ base) := by
  intro F
  filter_upwards [eventually_ge_atTop (0:ℝ),error977 l α c hc] with
    S hs hu θ ht h hh a J inst base f n y e hf hn hy he hft hnt hyt hw x
  have hf' : 0 ≤ F := (margins977 ha hr h₀ (Fintype.card D)).1
  have ha' : ∀ k, 0 ≤ a k := (margins967 hf' hs ht (le_refl (θ+S))).1
  constructor
  · apply tail971 (Cut.full I) A base _ (hn _) (ha' _) h₀
    intro i
    simpa only [height961,Fin.lastCases_last] using hnt (Fin.last N) i
  intro k w
  refine supply976 (Cut.full I) A (f k) (n k.castSucc) (e k) (y k) base
    (l k.castSucc) (l k.succ) (h k) w R r₀ (a k.castSucc) (a k.succ)
    (clock967 θ S k.castSucc - α) hr h₀ (ha' _) (hl _) (fun i => h₀.trans_le (hl _ i))
    (level977 k _).le (fun i => ?_) (hf k) (hn _) (hy k) (fun _ _ => c*S)
    (fun _ _ => hu.1) (fun i _ => hu.2 k i _ _ (hh k i) (h₀.le.trans (hl _ i)))
    (he k) (hft k) ?_ (hyt k) (hw k)
  · linarith only [(abs_le.mp (hh k i)).1]
  intro i
  simpa only [height961,Fin.lastCases_castSucc] using hnt k.castSucc i

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supplies978
