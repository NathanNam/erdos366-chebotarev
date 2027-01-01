import AA19Cost
import U18Orders

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.Flag Erdos366.Bands
open Erdos366.Columns Erdos366.Diagonal
variable [Fintype β] [Fintype γ] (A : Family p β) (pad : Bool) (c : ℝ → γ)
    {E : Type} [Field E] [NumberField E] {m : ℕ}
variable [IsGalois ℚ E] (g : β → Fontaine.Branch p E) (q : β → ℕ)
  (a : β → Fin m → 𝓞 E) (F : Coordinates p E m) (w : Fin m → ℝ) (P : ℕ) (H : ℝ)
open Erdos366.Transport

/-- Independence is imposed at original frequencies only. -/
def Free : Prop := ∀ (t : ℝ), 0 < t → ∀ v : Fontaine.Branch p E,
    LinearIndependent E (fun i : {i // t ∈ A.active i ∧ g i = v} =>
      fun j => (a i.val j : E))

/-- Turn the integral rows into precisely the data used in Lemma 6.18. -/
def data (hf : Free A g a) : Transport.Data p E β m where
  g := g
  b i j := a i j
  q := q
  active := A.active
  measurable j := (A.band j).measurable
  support := by
    obtain ⟨l,h,hl,_,hs⟩ := (band_total A.active A.band Finset.univ).compactRange
    exact ⟨l,h,hl,fun j _ hj => hs (mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hj⟩)⟩
  free := hf

variable (hf : Free A g a)

omit [IsGalois ℚ E] [Fintype γ] [NumberField E] in
theorem independent_cells (hf : Free A g a) (i : Cell A false γ) :
    Independent (slot A false g i) (fun z j => (entries A false a i z j : E)) := by
  rcases i with ⟨s,y,⟨u,_,rfl⟩|⟨h,_⟩⟩
  · exact free_aligned (data A g (fun _ => 0) a hf) u
  · contradiction

omit [Fintype β] in
theorem signed_eq {s t : Set (ℤ × β)} [hs : Fintype s] [ht : Fintype t] (h : s = t) (u : ℝ) :
    signedCost (fun z : s => (z.val.1,g z.val.2)) (fun z => q z.val.2) F
      (fun z j => (a z.val.2 j : E)) (fun j => u*w j) =
    signedCost (fun z : t => (z.val.1,g z.val.2)) (fun z => q z.val.2) F
      (fun z j => (a z.val.2 j : E)) (fun j => u*w j) := by
  subst t
  cases Subsingleton.elim hs ht
  rfl

theorem volume_integral (hc : ∀ y, MeasurableSet {u | c u = y}) :
    (∫ u in base p, Transport.cost (data A g q a hf) F w u / u^2) =
      ∑ i : Cell A false γ, ∫ u in piece c i, signedCost (slot A false g i)
        (entries A false q i) F (fun z j => (entries A false a i z j : E))
        (fun j => u*w j) / u^2 := by
  refine (integrate A false c hc _ _ ?_ ?_).2
  · intro i
    have h := (signed_laws (slot A false g i) (entries A false q i) F _
      (independent_cells A g a hf i)).2.2.2.1
    exact band_integrable (band_piece hc i) _ (h.comp
      (show Continuous (fun u : ℝ => (fun j => u*w j)) from by fun_prop))
  · intro i u hu
    let := (aligned_finite (data A g q a hf) u).fintype
    exact congrArg (fun x => x / u^2) (signed_eq g q a F w
      (show aligned (data A g q a hf) u = i.val from hu.1.2) u)

end
end Erdos366.Cells
