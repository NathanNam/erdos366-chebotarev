import SK1302End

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


open Gauss Real Finset PowerPrice OAI.NumberTheory.ExtendedRiemannHypothesis
attribute [local instance] Cone.costs
set_option maxHeartbeats 2300000
set_option maxRecDepth 64000
variable {K B X J Λ : Type} [Field K] [Field B] [Fintype X] [Nonempty X] [Fintype J]
    {ι : J → Type} [∀ j, Fintype (ι j)] (R : Rig K X ι)
    (b : ℕ) (hb : 0 < b) (hs : b^2 ≤ Nat.card X)
    {D : Λ → Type} [Fintype Λ] [∀ a, Fintype (D a)]
    (N : Λ → ℕ) (r : ∀ a, D a → Fin (N a+1) → X → K)
    (hr : ∀ a i k x, IsIntegral ℤ (r a i k x))
    (Q : Arena K B) (p : PriceAt B)
    (freq : ∀ a, ℕ → D a → ℝ) (t : Λ → ℝ) (S : ℝ)
    (m : (Σ a, D a) → ℝ) (α : ℝ)
    (q : ∀ j, ι j → ℝ)
    (V : View Plane X) (hV : V.Separates) (site : J → Plane)

theorem move1303 {ν : Type} [Finite ν] (u : Var X ι → ν)
    (w w₀ : ν → ℝ) (hq : Q.Generic p) (f : J → ℕ → ℝ)
    (h₀ : ∀ i, f i 0 = 0) (hf : ∀ i k, 0 ≤ f i k)
    (hc : ∀ i, ∀ z : ι i, w (u (.inl ⟨i,z⟩)) = w₀ (u (.inl ⟨i,z⟩)))
    (hw : ∀ i k, w (u (.inr (i,k))) = f i k.val)
    (hz : ∀ i k, w₀ (u (.inr (i,k))) = 0) :
    auxBody1155 (raw1172 R b hb hs V hV site) u Q p w ≤
      auxBody1155 (raw1172 R b hb hs V hV site) u Q p w₀ := by
  have hsig : sig (Q.x w ∘ u) = sig (Q.x w₀ ∘ u) := by
    funext i k
    exact congrArg (fun x => Q.var x (Arena.num ν (u (.inl ⟨i,k⟩)))) (hc i k)
  unfold auxBody1155
  refine sum_le_sum fun i _ => Leg.atSite_mono ?_ _
  change (embed1105 (cut1158 R b hb hs) u).leg Q p w i ≤
    (embed1105 (cut1158 R b hb hs) u).leg Q p w₀ i
  refine (auxLeg1159 R b hb hs u Q p w f hq h₀ hw i).le.trans
    (le_trans ?_ (auxLeg1159 R b hb hs u Q p w₀ 0 hq (fun _ => rfl) hz i).ge)
  rw [hsig]
  exact shrink1301 _ _ _ _ (h₀ i) (hf i)

theorem state1303 {I : Λ → Type} [∀ a, DecidableEq (D a)]
    (W : ∀ a, Plan692 (I a) (D a) (N a))
    (hq : Q.Generic p) (M : J → Prop) (μ : J → ℝ) (c κ H : ℝ)
    (a : ∀ i, ι i → ℝ) {ε : ℝ} (he : 0 ≤ ε) :
    let n := last999 b
    let T := raw1172 R b hb hs V hV site
    let e := addFee1158 (D:=D) (N:=N) (n:=n) (auxPay1173 (ι:=ι) M μ c b X)
    let s := change1076 W (mixedRadius1176 (X:=X) M a μ c b) (P:=Mark1106 D n)
    let y := load1107 N n freq t S b (weights1172 q M μ c b ε X) m α ε
    let z := load1107 N n freq t S b (PowerPrice.extend X (PowerPrice.wt q b) 0) m α 0
    let u := some ∘ aux1106 (D:=D) (J:=Var X ι) (n:=n) N
    auxBody1155 T u Q p (state1075 y (s + (b:ℝ) • e) κ b H) ≤
      auxBody1155 T u Q p (state1075 z (s + (b:ℝ) • e) κ b H) := by
  intro n T e s y z u
  have hp : 0 < (b:ℝ) := by exact_mod_cast hb
  have h := ordinary1301 M μ c hp he
  refine move1303 R b hb hs Q p V hV site u _ _ hq (masked1172 M μ c b ε)
    (fun i => (h i).1) (fun i => (h i).2) (fun _ _ => rfl) ?_ ?_
  · exact fun i k => (states1176 W q a μ c b κ ε H M hp y (fee1106 m α b)
      (fun _ => rfl)).1 (.inr (i,k))
  · intro i k
    change (0:ℝ) + κ / b * (mixedRadius1176 M a μ c b (.inr (i,k)) +
      b * auxPay1173 (ι:=ι) M μ c b X (.inr (i,k))) = 0
    by_cases hi : M i <;> simp [mixedRadius1176,auxPay1173,PowerPrice.extend,masked1172,hi,charges]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.move1303
#print axioms Erdos366.Skeleton.Neutral.state1303
