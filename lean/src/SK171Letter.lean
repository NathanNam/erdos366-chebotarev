import SK171Mass
import SK171Run
import SK171Pieces
import SK171Pull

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
set_option maxHeartbeats 6200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)
variable (p : Nat.Primes) (v : PPlace E p.val) (a : Plan d G)
variable (Z : ScaledModel v.val a.κ₀) (M : ℕ) [NeZero M]
variable (F : JetRange (G := G) d p v M)

open Global366.GainLink.Packet
open OAI.NumberTheory.Beal.Jets.Build

/-- Apply the meet part of 6.20(i) to one active unprimed letter.
The scale threshold precedes every choice of plan, model and exponent.
Only the precision and the precision-dependent root may be chosen later. -/
theorem letterCredit (pr : Finset Nat.Primes) (hp : p ∈ pr) (i : ↥d.positiveMass) :
    ∀ᶠ g : ℕ in atTop, ∀ (a : Plan d g) (W : ScaledModel v.val a.κ₀) (l : ℕ), l ≤ g^40 →
    ∃ (C : ℕ) (cut : ℕ → ℕ), ∀ (m : ℕ) [NeZero m] (hd : modulus pr l ∣ m)
      (D : JetRange (G := g) d p v m), C ≤ D.prec → cut D.prec ≤ D.root →
      (∀ r : LiveRun d, d.mesh.z r.val.2.2.1 * (g:ℝ)^60 ≤
        Erdos366.Rho.top v.val.resPrime D.N D.prec D.root) →
      Asymptotic.const W.U
        (a.out.mass * (R (counts d.marked i.val) * ((l:ℝ) * Real.log p.val))) ≤
        prefixOverlap d p v a W m D pr l hd (.inl (.inl i)) := by
  obtain ⟨C,hC,hs⟩ := Erdos366.Scalar.proposition_6_20 (v := v.val)
    (tileBands d i v.val.resPrime) (Erdos366.SplitDigits.incl v.val)
    (tileAut d i) (tileOrder d i) (tilePieces d i v.val)
  filter_upwards [prefixDepth p C hC] with g hg
  intro a W l hl
  have hv : v.val.resPrime = p := Subtype.ext v.property
  have hval : Erdos366.Scalar.valP v.val.resPrime (modulus pr l) =
      (l:ℝ) * Real.log p.val := by rw [hv, modulusVal p pr hp]
  have hh : C * (1 + Erdos366.Scalar.valP v.val.resPrime (modulus pr l)) < (g:ℝ)^60 :=
    by rw [hval]; exact hg l hl
  obtain ⟨c,_,hprec⟩ := hs W a.out a.pos ((g:ℝ)^60)
  choose! cut hcut using hprec
  refine ⟨c,cut,?_⟩
  intro m _ hd D hc hr htop
  let : NeZero (modulus pr l) := ⟨(modulusPositive _ _).ne'⟩
  let U := (Finset.univ : Finset (PriorTile d i)).toList
  have hu : ∀ j, j ∈ U := fun j => Finset.mem_toList.mpr (Finset.mem_univ j)
  have he := (((hcut D.prec hc).2 D.root hr (modulus pr l) m D.divides hd 0 U hu).1 hh).2.1
  rw [tileMass, hval, BProbe.scale_apply, Erdos366.Scalar.residue, zero_add, inf_comm] at he
  rw [← he]
  exact sub_le_sub (Probe.len_mono (inf_le_inf le_rfl
    (tilePull d p v a W m D i U (tileRun d i v.val.resPrime) htop))) le_rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.letterCredit
