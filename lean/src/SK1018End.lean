import SK1017End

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
variable {K U : Type} [Field K] [NumberField K] {v : FinPlace K} [Fintype U]
    {κ : ℝ} {L : ScaledModel v κ} (I : Sector)
    {X : L.ι → Type} [∀ j, Finite (X j)] [∀ j, Nonempty (X j)]
    (A : ∀ j, Env (X j)) {N : ℕ}
set_option maxHeartbeats 18500000
set_option maxRecDepth 62000


variable (P : Finset Nat.Primes) {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    (σ : F →+* L.B) {Z : Type} [Finite Z] (proj : ∀ j, X j → Z)

def component1018 (k : U) (f : Z → F) (τ : F →+* F) (inv : Bool)
    (j : L.ι) (z : X j × (U → alphabet998 L P j)) :=
  signal1017 P σ proj U (τ ∘ f) j z + letter998 (X:=X) P F σ U k inv j z

omit [∀ j, Finite (X j)] [∀ j, Nonempty (X j)] in
theorem lift1018 (k : U) (f : Z → F) (τ : F →+* F) (inv : Bool)
    (hf : ∀ᶠ j in L.U, (A j).Typed I (f ∘ proj j)) (ha : ∀ x, IsIntegral ℤ (f x)) :
    lifts982 (L:=L) I (tagged998 I A P U) (component1018 P σ proj k f τ inv)
      (fun j z => L.red j (component1018 P σ proj k f τ inv j z)) := by
  have hp := lift1017 I A P σ proj U (τ ∘ f) (hf.mono fun _ e => e.post τ)
    (fun x => (ha x).map τ.toIntAlgHom)
  have hn := lifts998 I A P F σ k inv
  have hu := plus982 I (tagged998 I A P U) hp hn
  unfold lifts982 at *
  filter_upwards [hu] with j hj
  exact ⟨hj.1,fun z => ⟨(hj.2 z).1,rfl⟩⟩

omit [Finite Z] in
theorem tap1018 (k : U) (f : Z → F) (τ : F →+* F) (inv : Bool)
    (h : U → ℝ) {t : ℝ} (ht : t ≤ h k)
    (r : Read L.series A) (hf : Read.tap (up t) (fun j => f ∘ proj j) ≤ r) :
    Read.tap (up t) (fun j z => L.red j (component1018 P σ proj k f τ inv j z)) ≤
      r.prod (noise986 L.series I (alphabet998 L P) h) := by
  apply Read.le_iff.mpr
  intro W z hz
  obtain ⟨hs,hn⟩ := sees_prod.mp hz
  have hx := (sees_tap.mp (hs.mono hf)).2
  have hy := (sees_tap.mp (sees_pi.mp hn k)).2
  exact sees_tap.mpr ⟨hz.assigns,hx.map₂ (hy.cool (by simp [ht]))
    (fun j a v => L.red j (σ (τ a) + label997 P (L.b j.1) F L σ inv v))⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.component1018
#print axioms Erdos366.Skeleton.Neutral.lift1018
#print axioms Erdos366.Skeleton.Neutral.tap1018
