import SK1731End
import SK1720End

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


open Erdos366.Raise Erdos366.Rho Erdos366.SplitDigits OAI.NumberTheory.Beal.Profile
open Erdos366.BatchGate Erdos366.RingGate Finset
open scoped NumberField BigOperators
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {v : FinPlace E} {κ : ℝ} (Z : ScaledModel v κ)
  {I : Type} [Fintype I] (t : Readings E I G)
  (H : ℝ) (ord : I ≃ Fin (Fintype.card I))
  {m a N : ℕ} (r s : ℕ) (q : Fin N → ℕ) (W : Fin m → Band)
  (f : Gal(E/ℚ) → Fin m → Fin a → I → ℝ) (w : ∀ j, PPlace E (q j) → I → ℝ)
  {V T : Type} [Finite V] [Nonempty V] [Finite T] [Nonempty T]
  (D : Env T) (A : Env V) (σ : T → V × t.Ω)
  (F R : Read Z.series (fun _ => D)) (Y : Read Z.series (fun _ => t.env))

def recovers1735 (S : Finset (Curve1731 Z t.env)) : Prop :=
  ∀ Y₁, available1731 Z t.env G S Y₁ → ∀ (α : Fin t.A) (b : Fin (batch G)),
  let a₀ := t.floor α+H/2
  let X := fun c => signal t α b (ident1615 E I c)
  ∀ c, Read.tap (up a₀) (fun _ => X c) ≤ Y₁ →
    (∀ z, ord z < ord c → Read.tap (up (a₀+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
    (∀ g k i, jet1559 t Z g (i.val+1) r s (W k) (a₀+f g k i c/(G:ℝ)^2) (X c) ≤ Y₁) ∧
    ∀ j u, Read.tap (up (a₀+w j u c/(G:ℝ)^2)) (fun _ y => residueMap u.val (X c y)) ≤ Y₁

theorem combine1735
    (jets : ∀ (α : Fin t.A) (b : Fin (batch G)) (g : Gal(E/ℚ)) (k : Fin m) (i : Fin a),
    ∃ S : Finset (Curve1731 Z t.env),
      (∀ Q ∈ S, good1731 Z D A t.env σ F R Y Q) ∧
      ∀ Y₁, available1731 Z t.env G S Y₁ →
      let a₀ := t.floor α+H/2
      let X := fun c => signal t α b (ident1615 E I c)
      ∀ c, Read.tap (up a₀) (fun _ => X c) ≤ Y₁ →
        (∀ z, ord z < ord c → Read.tap (up (a₀+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
        jet1559 t Z g (i.val+1) r s (W k) (a₀+f g k i c/(G:ℝ)^2) (X c) ≤ Y₁)
    (places : ∀ (α : Fin t.A) (b : Fin (batch G)) (j : Fin N) (u : PPlace E (q j)),
    ∃ S : Finset (Curve1731 Z t.env),
      (∀ Q ∈ S, good1731 Z D A t.env σ F R Y Q) ∧
      ∀ Y₁, available1731 Z t.env G S Y₁ →
      let a₀ := t.floor α+H/2
      let X := fun c => signal t α b (ident1615 E I c)
      ∀ c, Read.tap (up a₀) (fun _ => X c) ≤ Y₁ →
        (∀ z, ord z < ord c → Read.tap (up (a₀+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
        Read.tap (up (a₀+w j u c/(G:ℝ)^2)) (fun _ y => residueMap u.val (X c y)) ≤ Y₁) :
    ∃ S : Finset (Curve1731 Z t.env),
      (∀ Q ∈ S, good1731 Z D A t.env σ F R Y Q) ∧ recovers1735 Z t H ord r s q W f w S := by
  let J := Fin t.A × Fin (batch G) × Gal(E/ℚ) × Fin m × Fin a
  let K := Fin t.A × Fin (batch G) × (Σ j : Fin N, PPlace E (q j))
  let hj := fun (x : J) (Y₁ : Read Z.series (fun _ => t.env)) =>
    let (α,b,g,k,i) := x
    let a₀ := t.floor α+H/2
    let X := fun c => signal t α b (ident1615 E I c)
    ∀ c, Read.tap (up a₀) (fun _ => X c) ≤ Y₁ →
      (∀ z, ord z < ord c → Read.tap (up (a₀+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
      jet1559 t Z g (i.val+1) r s (W k) (a₀+f g k i c/(G:ℝ)^2) (X c) ≤ Y₁
  let hk := fun (x : K) (Y₁ : Read Z.series (fun _ => t.env)) =>
    let (α,b,y) := x
    let j := y.1
    let u := y.2
    let a₀ := t.floor α+H/2
    let X := fun c => signal t α b (ident1615 E I c)
    ∀ c, Read.tap (up a₀) (fun _ => X c) ≤ Y₁ →
      (∀ z, ord z < ord c → Read.tap (up (a₀+H/(2*(G:ℝ)^2))) (fun _ => X z) ≤ Y₁) →
      Read.tap (up (a₀+w j u c/(G:ℝ)^2)) (fun _ y => residueMap u.val (X c y)) ≤ Y₁
  have hu : ∀ x : J ⊕ K, ∃ S : Finset (Curve1731 Z t.env),
      (∀ Q ∈ S, good1731 Z D A t.env σ F R Y Q) ∧
      ∀ Y₁, available1731 Z t.env G S Y₁ → Sum.elim hj hk x Y₁ := by
    rintro (⟨α,b,g,k,i⟩ | ⟨α,b,j,u⟩)
    · exact jets α b g k i
    · exact places α b j u
  obtain ⟨S,hS,hr⟩ := collect1731 (G:=G) Z D A t.env σ F R Y (Sum.elim hj hk) hu
  refine ⟨S,hS,?_⟩
  intro Y₁ av α b a₀ X c mid prev
  exact ⟨fun g k i => (show hj (α,b,g,k,i) Y₁ from hr _ av (.inl (α,b,g,k,i))) c mid prev,
    fun j u => (show hk (α,b,⟨j,u⟩) Y₁ from hr _ av (.inr (α,b,⟨j,u⟩))) c mid prev⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.recovers1735
#print axioms Erdos366.Skeleton.Neutral.combine1735
