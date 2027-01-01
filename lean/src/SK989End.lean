import SK987End
import SK988End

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
variable {ι U : Type} {u : Ultrafilter ι} (C : Series u) [Fintype U]
    (I : Sector) (Y : ι → Type) [∀ j, Finite (Y j)] [∀ j, Nonempty (Y j)]
    (h : U → ℝ)
set_option maxHeartbeats 6700000
set_option maxRecDepth 35000

variable {X : ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    {A : ∀ j, Env (X j)}

theorem productTap989 (p : Read C A) (k : U) {Z : ι → Type} (g : ∀ j, Y j → Z j) :
    Read.tap (up (h k)) (fun j z => g j (z.2 k)) ≤ p.prod (noise986 C I Y h) := by
  apply Read.le_iff.mpr
  intro W z H
  exact sees_tap.mpr ⟨H.assigns,
    (sees_tap.mp ((sees_prod.mp H).2.mono (access986 C I Y h k g))).2⟩

def bill989 (b : ∀ j, Body (C.lab j) (X j))
    (q : ∀ j, Body (C.lab j) (X j × (U → Y j))) (A : ∀ j, Env (X j)) :=
  Asymptotic.mk u (fun j => (Body.tap (C.lab j) 0 id +
    ((b j).comap Prod.fst +
      ∑ k, Body.tap (C.lab j) (up (h k)) (fun z : X j × (U → Y j) => z.2 k) + q j)).cost
        ((A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))))

theorem cost989 (hh : ∀ k, 0 ≤ h k)
    (bare windows : Read C A) (hb : bare ≤ windows)
    (Q : Read C (fun j => (A j).prod (Env.pi (fun _ : U => Env.atom I (Y j)))))
    {b : ∀ j, Body (C.lab j) (X j)}
    {q : ∀ j, Body (C.lab j) (X j × (U → Y j))}
    (hr : bare.Realizes b) (hq : Q.Realizes q)
    (integral fee : Asymptotic u)
    (hu : (windows.prod (noise986 C I Y h) ⊔ Q).UB (windows.prod (noise986 C I Y h))
      (fee + integral)) :
    (bill989 C I Y h b q A - bare.cost) -
      (tapBill986 u I Y h + integral) - (windows.cost - bare.cost) ≤ fee := by
  have e : (bare.prod (noise986 C I Y h) ⊔ Q).cost = bill989 C I Y h b q A :=
    ((product987 C I Y h hr).sup hq).cost
  rw [← e]
  exact subtract988 C I Y h hh bare windows hb Q integral fee hu

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.productTap989
#print axioms Erdos366.Skeleton.Neutral.bill989
#print axioms Erdos366.Skeleton.Neutral.cost989
