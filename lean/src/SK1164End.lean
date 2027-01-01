import SK1164Trial
import SK1164Copy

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


open Finset Gauss Cone.Proof OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 4500000
set_option maxRecDepth 38000
variable {X K ν : Type} [Field K] (T : Trial K ν X)

/-- One floor over all finite trials with their taps in the specified
sites and all assignments typed in I. This choice is made before the
alphabet, the values of the polynomial entries, or any lab and weights. -/
theorem prices1164 (I : Sector) (F : Finset Plane) :
    ∃ a : ℝ, ∀ t ≤ a, ∀ {Y k μ B : Type} [Finite Y] [Nonempty Y] [Field k]
      [Finite μ] [Field B] (T₀ : Trial k μ Y),
      T₀.env.Typed I id → (∀ s ∈ T₀.tap.supp, s ∈ F) →
      ∀ (e : Arena k B) (p : PriceAt B) (w : μ → ℝ),
      (normalized1164 T₀ t).price e p w =
        T₀.price e p w + T₀.env.drift (-up t) := by
  obtain ⟨a,ha⟩ := commonLow1164 I F
  refine ⟨a,?_⟩
  intro t ht Y k μ B fy ny fk fμ fB T₀ hi hf e p w
  have he : (T₀.body e p w + Body.tap p.lab (up t) id).cost T₀.env =
      (T₀.body e p w).cost T₀.env :=
    ha t ht T₀.env hi T₀.tap (fun _ _ h => T₀.sep _ _ h) hf p.lab _
  rw [Trial.price,body1164,Costs.cost_shift _ ((T₀.body_sep e p w).add_right _)]
  exact congrArg (· + T₀.env.drift (-up t)) he

/-- The two contexts can use unrelated coefficient and value fields,
leg sets, weights, and labs. The common assignment drift cancels. -/
theorem difference1164 (I : Sector) (F : Finset Plane) :
    ∃ a : ℝ, ∀ t ≤ a, ∀ {Y k k' μ μ' B B' : Type}
      [Finite Y] [Nonempty Y] [Field k] [Field k'] [Finite μ] [Finite μ']
      [Field B] [Field B'] (P : Trial k μ Y) (Q : Trial k' μ' Y),
      P.env = Q.env → P.env.Typed I id → (∀ s ∈ P.tap.supp, s ∈ F) →
      (∀ s ∈ Q.tap.supp, s ∈ F) →
      ∀ (e : Arena k B) (p : PriceAt B) (w : μ → ℝ)
        (f : Arena k' B') (q : PriceAt B') (z : μ' → ℝ),
      (normalized1164 P t).price e p w - (normalized1164 Q t).price f q z =
        P.price e p w - Q.price f q z := by
  obtain ⟨a,ha⟩ := prices1164 I F
  refine ⟨a,?_⟩
  intro t ht Y k k' μ μ' B B' fy ny fk fk' fμ fμ' fB fB' P Q he hi hp hq e p w f q z
  have hq' : Q.env.Typed I id := he ▸ hi
  rw [ha t ht P hi hp,ha t ht Q hq' hq,he,add_sub_add_right_eq_sub]

/-- Uniformly for every lab, both finite-place losses and the
two changes in the cold price are preserved. -/
theorem losses1164 [Finite X] [Nonempty X] [Finite ν] {D : Type}
    [Field D] [NumberField D] {i : D →+* K} (U : Gauss.System i) :
    ∀ᶠ t : ℝ in atBot,
    (normalized1164 T t).tap.Has 0 id ∧
    (∀ (w : ν → ℝ) {v r} (q : U.Ω v r),
      U.loss (normalized1164 T t) w q = U.loss T w q) ∧
    (∀ w z, U.coldPrice (normalized1164 T t) w - U.coldPrice (normalized1164 T t) z =
      U.coldPrice T w - U.coldPrice T z) := by
  obtain ⟨I,hi⟩ := T.env.typed_exists
  obtain ⟨a,h⟩ := difference1164 I T.tap.finite_supp.toFinset
  filter_upwards [eventually_le_atBot a] with t ht
  have hf : ∀ s ∈ T.tap.supp, s ∈ T.tap.finite_supp.toFinset :=
    fun _ hs => by simpa using hs
  refine ⟨zero1164 T t,?_,?_⟩
  · intro w v r q
    exact h t ht T T rfl hi hf hf U.arena U.cold w U.arena (U.lab q) w
  · intro w z
    exact h t ht T T rfl hi hf hf U.arena U.cold w U.arena U.cold z


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prices1164
#print axioms Erdos366.Skeleton.Neutral.difference1164
#print axioms Erdos366.Skeleton.Neutral.losses1164
