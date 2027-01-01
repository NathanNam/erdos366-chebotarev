import AbelPsi
import AbelF
import AbelError
import AbelProduct

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology ArithmeticFunction.vonMangoldt
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open Weighted93 Global366.PulsePNT
variable {M : ℕ} [NeZero M]

theorem product_all (hm : M.Prime) (hl : 2 < M) : ProductExtension M := by
  intro d s hg χ
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨A,ha,ta,va⟩ := arch_extension χ
  obtain ⟨J,hj,tj,vj,rj⟩ := pulse_extension hm hl χ d
  obtain ⟨K,hK⟩ := err_mean
  obtain ⟨he,te,ve⟩ := err_extension hm hl χ d (hK hm hl χ d)
  exact assemble_product hm hl χ d s hg A J _ ha ta va hj tj vj rj he te ve

theorem large_product : Large ProductExtension :=
  ⟨3,fun _ _ h hm => product_all hm (by omega)⟩

theorem fixed_identity (hm : M.Prime) (hl : 2 < M) : FixedIdentity M :=
  fixed_of_product hm hl (product_all hm hl)

theorem large_fixed_identity : Large FixedIdentity := fixed_large_of_product large_product

theorem reverse_identity (hm : M.Prime) (hl : 2 < M) : ReverseIdentity M :=
  (fixed_reverse_iff hm hl).mp (fixed_identity hm hl)

theorem fixed_values (hm : M.Prime) (hl : 2 < M) : FixedValues M := by
  intro d s hg
  rw [← fixed_identity hm hl d s hg]
  exact fixed_converges hm hl d s hg

theorem fixed_test_at (hm : M.Prime) (hl : 2 < M) : FixedTestAt M := by
  intro X D ht hL h0 h1 d hd s hg hs
  have ha := Corr.fixed_limit hl X D ht hL h0 h1 d hd s hg hs
  unfold ArchLimit at ha
  have hp := fixed_values hm hl d s hg
  rw [fixed_negative hm hl d s hg] at hp
  have ht' := ha.add (hp.comp ht)
  rw [add_neg_cancel] at ht'
  apply ht'.congr'
  filter_upwards with n
  have hd' := hd n
  rw [← h1 n] at hd'
  have hn := (test_finite hm hl d s (h0 n) hd' hg (hs n)).2
  rw [h1 n] at hn
  simp only [Function.comp_apply,pulseSeq,pieces,hn]

theorem table_pairs (hm : M.Prime) (hl : 2 < M) : TablePairs M :=
  at_split.mpr ⟨two_pulse_at hm hl, fixed_test_at hm hl⟩

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms product_all
#print axioms large_product
#print axioms fixed_identity
#print axioms large_fixed_identity
#print axioms reverse_identity
#print axioms fixed_values
#print axioms fixed_test_at
#print axioms table_pairs
