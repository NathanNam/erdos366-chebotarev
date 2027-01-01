import Z19List
import S14Merge

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val
variable {α : Type} (Z : ScaledModel v κ) (e : E →+* ℂ_[v.resPrime])
    (g : E ≃ₐ[ℚ] E) (j : ℕ) (A : Fin m → 𝓞 E) (a : ℝ)
    (f : α → ℝ → ℝ) (D : Finset α)

theorem row_rejoin (hκ : 0 < κ) (hJ : 1 ≤ J) (hn : 1 ≤ n)
    (hj : j ≤ J) (hl : J+n-1 ≤ l+1) (hk : l+1 < k)
    (hb : IsBand s) (hD : D.Nonempty)
    (hf : ∀ i ∈ D, Admissible s (Rho.top v.resPrime n (l+1) k) (f i)) :
    (arithmetic Z I e g a j (l+1) k (high D f)).pull (up a)
        (fun _ => rowO E (p^(l+1)) A) =
      stack (up a) D (fun i => (arithmetic Z I e g a j (l+1) k (f i)).pull (up a)
        (fun _ => rowO E (p^(l+1)) A)) := by
  rw [Sep.merge Z I e g a hκ hJ hn hj hl hk hb hD hf,stack,stack,dite_eq_left hD,dite_eq_left hD]
  let R := fun _ : Z.ι => rowO E (p^(l+1)) A
  exact map_finset_sup' (⟨(·.pull (up a) R),fun C D => Probe.pull_sup R C D (up a)⟩ :
    SupHom (Probe Z.series I (fun _ => ModO E (p^(l+1))))
      (Probe Z.series I (fun _ => Fin m → ModO E (p^(l+1))))) hD
        (fun i => arithmetic Z I e g a j (l+1) k (f i))

end
end Erdos366.Aligned
