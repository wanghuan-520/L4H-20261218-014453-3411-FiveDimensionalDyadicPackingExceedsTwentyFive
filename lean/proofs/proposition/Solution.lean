import Target
import Assemble
import Sharded

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  PackingFive.disproofFrom PackingFive.coversRaw PackingFive.certificate PackingFive.verified
