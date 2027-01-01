import SK211Jet
import SK211HProject
import SK211Block
import SK211WTaps
import SK211Away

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


open WindowPrice ShortRows
variable (b : Stage d) (t : Option S → ℝ) (U : ℝ) (a : Plan d G) (l : ℕ)
  (v : FinPlace E) (Z : ScaledModel v a.κ₀)
  (W : World Z.series) (x : W.Val (fun _ => (first d a).Ω))

/-- Retain the block at the prescribed priority. At the extra height
only earlier blocks are discarded. No bound on their coefficients is
needed, since the corresponding observations are exact. -/
theorem low211 (z H : ℝ) (hc : markerClause d a) (hz : 0 < z) (hH : 0 ≤ H)
    (hle : H ≤ z * (G:ℝ)^300 / jetLoss d)
    (hx : W.Sees (((plain d b t U a l).scale z).read Z) x)
    (α : Fin a.A) (r : Fin (batch G)) (h : Option S) (k : Idx n h)
    (hU : H ≤ z*(a.floor α+U))
    (hg : ∀ j, d.form.priority j < d.form.priority h → H ≤ z*(a.floor α+t j))
    (g : Gal(E/ℚ)) (m N prec root : ℕ) (hm : m < d.mesh.N)
    (u : ℝ) (hu : u ∈ Set.Ico (d.mesh.z m) (d.mesh.z (m+1)))
    (hq : 0 < orders d h g u k) (hN : 1 ≤ N)
    (hp : Fintype.card L + N - 1 ≤ prec) (hr : prec < root)
    (ht : d.mesh.z d.mesh.N * (z * (G:ℝ)^300 / jetLoss d) ≤
      Erdos366.Rho.top v.resPrime N prec root)
    (M : 𝓞 E) (f : Active211 d g u (orders d h g u k) → 𝓞 E)
    (he : ∀ c, ((∑ i, f i * b.rows (.inl i.val) c : 𝓞 E) : E) =
      M * d.rows.finalRows g u (column n h k) c) :
    let B := fun c => ∑ i, f i * b.rows (.inl i.val) c
    HasCell211 Z a.out g (orders d h g u k) prec root (d.mesh.z m) (d.mesh.z (m+1))
      H W (fun j ω => ∑ c : Idx n h, B (column n h c) *
        signalY184 d a (α,r,column n h c) (x j ω)) := by
  intro B
  let A := Active211 d g u (orders d h g u k)
  let X : A → W.Val (fun _ => 𝓞 E) :=
    fun i j ω => primedValue d r (first d a) α (.inl (.inl i.val)) (x j ω)
  let Y : Coord n S → W.Val (fun _ => 𝓞 E) :=
    fun c j ω => signalY184 d a (α,r,c) (x j ω)
  let T := fun c => if block c = h then B c else 0
  have hp₀ := bandPos183 d.mesh hm.le
  have hu₀ := hp₀.trans_le hu.1
  have hq' : orders d h g u k ≤ Fintype.card L :=
    levelBound d g hu₀ (column n h k)
  have he' := (mul_le_mul (d.mesh.increasing.monotoneOn
    (show m+1 ≤ d.mesh.N from hm) (le_refl d.mesh.N) hm) hle hH (bandPos183 d.mesh le_rfl).le).trans ht
  obtain ⟨h₁,h₂⟩ := plainTaps211 d b t U a l Z z hx
  have hp' : orders d h g u k + N - 1 ≤ prec := by omega
  have hh (i : A) := jet211 d b t U a l v Z W x z H hc hz hH hle hx α r i.val g m
    (orders d h g u k) N prec root hm hq (i.property.trans_eq
      ((d.step i.val.val).on_cell g m hm u hu)) hN hp hr ht
  have hproj := project211 Z a.out g a.pos hq hN hp' hr hp₀ hH he' X Y f
    (fun i c => b.rows (.inl i.val) c) T hh
    (fun i => (h₁ α r (.inl i.val)).mono hU)
    (fun c hne => (h₂ α r c).mono (hg _ (earlier211 d h k g hu₀ hq M B he hne)))
  refine World.Has.congr hproj (.of_forall fun j => funext fun ω => ?_)
  exact congrArg (modO (v.resPrime.val^prec)) (blockSum211 n h B (fun c => Y c j ω))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.low211
