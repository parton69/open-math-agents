import OddCofactor15.Certificate025
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_no_admissible9 : Certificate := (P D (E (J 7 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem no_admissible9 : (State.search 1 1 5 9).Closed :=
  checkCertificate_sound cert_no_admissible9 _ (by decide +kernel)

end OddCofactor15
