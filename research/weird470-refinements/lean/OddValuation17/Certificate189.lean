import OddValuation17.Certificate188

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1512 : Certificate := (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 105 D) D)) D)) D) D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P D D) (E (P (P (P D (E (P D (E (J 117 D) D)) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 153 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 241 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 269 D) D)) D) D) (E (J 441 D) D)) (E (J 581 D) D)) D) D) D)) D) D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1512 : (State.search 5 6 41 6).Closed :=
  checkCertificate_sound cert_chunk1512 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1513 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 233 D) D)) D) D) (E (J 353 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 405 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 521 D) D)) D) D) (E (J 2111 D) D)) D)) D) D) (E (J 65 (P (P (P D (E (J 1159 D) D)) D) (E (J 29327 D) D))) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 63 (P (P (P (P D (E (J 735 D) D)) D) (E (J 1887 D) D)) D)) D)) (E (J 67 (P (P D (E (J 1231 D) D)) D)) D)) D) D) (E (J 75 D) D)) D) D) (E (J 93 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1513 : (State.search 7585 9576 43 4).Closed :=
  checkCertificate_sound cert_chunk1513 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1514 : Certificate := (P (P (S (State.search 5 6 41 6) chunk1512) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 169 D) D)) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 253 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 279 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 329 D) D)) D) D) (E (J 631 D) D)) D)) D) D) (E (J 61 (P (P (P (P (P D (E (J 507 D) D)) D) (E (J 875 D) D)) D) D)) D)) D) D) D)) D) D)) (E (S (State.search 7585 9576 43 4) chunk1513) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1514 : (State.search 5 6 37 6).Closed :=
  checkCertificate_sound cert_chunk1514 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1515 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (P D (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 357 D) D)) D) D) D)) (E (P (P (P (P D (E (J 445 D) D)) D) D) (E (J 1251 D) D)) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P (P D (E (J 365 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 63 (P (P (P D D) (E (J 1169 D) D)) D)) D)) (E (J 65 (P (P D D) (E (J 3247 D) D))) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1515 : (State.search 155 192 43 5).Closed :=
  checkCertificate_sound cert_chunk1515 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1516 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) (E (J 107 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 343 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 239 D) D)) D) D) (E (J 557 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1516 : (State.search 5735 7296 41 4).Closed :=
  checkCertificate_sound cert_chunk1516 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1517 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P (P D (E (P D (E (P D D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 63 (P (P (P D D) (E (J 1567 D) D)) D)) D)) (E (J 65 (P (P D D) (E (J 10961 D) D))) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 63 (P (P D (E (J 1703 D) D)) D)) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 77 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1517 : (State.search 145 180 43 5).Closed :=
  checkCertificate_sound cert_chunk1517 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1518 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 83 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 197 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) D)) D) D) (E (J 1335 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) (E (J 147 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 255 D) D)) D) D) (E (J 499 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1518 : (State.search 5365 6840 41 4).Closed :=
  checkCertificate_sound cert_chunk1518 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1519 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 209 D) D)) (E (J 235 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 415 D) D)) (E (J 539 D) D)) D) D)) D)) D) (E (J 59 (P (P (P (P (P (P (P (P (P D D) D) (E (J 319 D) D)) (E (J 365 D) D)) D) (E (J 523 D) D)) D) D) (E (J 2171 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P D D) D) (E (J 497 D) D)) (E (J 613 D) D)) D) (E (J 1253 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1519 : (State.search 4495 5760 41 4).Closed :=
  checkCertificate_sound cert_chunk1519 _ (by decide +kernel)

end OddValuation17
