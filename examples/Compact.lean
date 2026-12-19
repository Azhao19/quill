import Mathlib.Topology.Compactness.Compact

-- Ask Quill for IsClosed.isCompact, isCompact_univ, IsCompact.image or
-- IsClosed.preimage. These proofs come directly from the imported module.

-- This local proof combines two library lemmas and the existing vocabulary
-- for continuous functions and inverse images.
theorem compact_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] (f : X → Y) (hf : Continuous f) (t : Set Y) (ht : IsClosed t) :
    IsCompact (f ⁻¹' t) :=
  (ht.preimage hf).isCompact
