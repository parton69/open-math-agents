import OddValuation17.Certificate073

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk592 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) (E (J 105 D) D)) D) D) (E (J 139 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) (E (J 165 D) D)) D) (E (J 245 D) (E (J 281 D) D))) (E (P D (E (J 285 D) D)) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 121 D) D)) (E (J 129 D) D)) D) D) (E (J 171 D) D)) D) D) (E (J 289 D) D)) D) (E (J 661 D) (E (J 1015 D) D))) (E (J 2473 D) D))) (E (J 41 (P (P (P D (E (J 365 D) D)) D) (E (J 1247 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk592 : (State.search 46529 58944 37 3).Closed :=
  checkCertificate_sound cert_chunk592 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk593 : Certificate := (P (P (P (P (S (State.search 46529 58944 37 3) chunk592) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 (P D D)) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 315 D) D)) (E (J 383 D) D)) D) D) (E (J 1371 D) D)) D)) (E (J 53 D) D))) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 189 D) D)) D) (E (J 213 D) D)) D) D) (E (J 273 D) D)) (E (J 305 D) D)) D) (E (J 407 D) D)) D) D) (E (J 991 D) D)) (E (J 2167 D) D))) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk593 : (State.search 46529 58944 29 3).Closed :=
  checkCertificate_sound cert_chunk593 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk594 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 73 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 107 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 101 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 151 D) D)) D) D) (E (J 195 D) D)) (E (J 219 D) D)) D) D) (E (J 371 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk594 : (State.search 38437 49120 47 3).Closed :=
  checkCertificate_sound cert_chunk594 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk595 : Certificate := (P (P (P (S (State.search 38437 49120 47 3) chunk594) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 215 D) D)) D) D) (E (J 313 D) D)) (E (J 379 D) D)) D) D) (E (J 1325 D) D)) D)) (E (J 51 D) D))) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 481 D) D)) (E (J 653 D) D)) D) D)) (E (J 55 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk595 : (State.search 38437 49120 41 3).Closed :=
  checkCertificate_sound cert_chunk595 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk596 : Certificate := (P (P (P (P (P (S (State.search 38437 49120 41 3) chunk595) D) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 169 D) D)) D) (E (J 181 D) D)) D) D) D) (E (J 217 D) D)) D) D) (E (J 263 D) D)) D) (E (J 313 D) D)) D) D) (E (J 461 D) D)) (E (J 561 D) D)) D) (E (J 1049 D) D)) D) D)) (E (J 65 D) D))) D) D) (E (J 93 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 193 D) D)) (E (J 195 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 211 D) D)) D) (E (J 219 D) D)) D) D) (E (J 229 D) D)) D) D) (E (J 245 D) D)) (E (J 249 D) D)) D) D) D) D) (E (J 283 D) D)) (E (J 293 D) D)) D) D) (E (J 323 D) D)) D) (E (J 351 D) D)) D) D) D) D) D) D) (E (J 533 D) D)) D) (E (J 643 D) D)) (E (J 721 D) D)) D) (E (J 975 D) D)) (E (J 1197 D) D)) D) (E (J 2319 D) D)) D)) (E (J 101 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk596 : (State.search 38437 49120 31 3).Closed :=
  checkCertificate_sound cert_chunk596 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk597 : Certificate := (E (J 23 (P (P (P (S (State.search 38437 49120 31 3) chunk596) (E (J 115 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 331 D) D)) (E (J 337 D) D)) D) D) (E (J 361 D) D)) D) D) (E (J 389 D) D)) D) (E (J 413 D) D)) D) D) (E (J 457 D) D)) D) D) (E (J 517 D) D)) (E (J 541 D) D)) D) D) D) D) (E (J 731 D) D)) (E (J 791 D) D)) D) D) (E (J 1075 D) D)) D) (E (J 1445 D) D)) D) D) D) D) D)) (E (J 133 D) D))) D) D)) (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (J 51 (P (P (P (P D (E (J 513 D) D)) D) D) (E (J 15957 D) D))) D)) D) (E (J 57 (P (P D (E (J 1791 D) D)) (E (J 86395 D) D))) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 167 D) D)) D) D)) (E (J 23 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk597 : (State.power 2023 2456 19 1 3).Closed :=
  checkCertificate_sound cert_chunk597 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk598 : Certificate := (P (P (P (P (P (P D D) (E (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 51 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 55 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) (E (J 81 D) D)) (E (J 91 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 69 D) D)) D) D) (E (J 83 D) D)) D) (E (J 99 D) D)) (E (J 113 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 109 D) D)) D) D) (E (J 145 D) D)) D) (E (J 203 D) D)) (E (J 263 D) D)) D) (E (J 819 D) D))) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk598 : (State.search 34391 41760 29 4).Closed :=
  checkCertificate_sound cert_chunk598 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk599 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 89 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 143 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) (E (J 121 D) D)) D) D) (E (J 171 D) D)) D) (E (J 257 D) D)) D)) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) (E (J 133 D) D)) D) D) (E (J 177 D) D)) D) D) (E (J 307 D) D)) D) (E (J 757 D) D)) (E (J 4703 D) D))) D)) D) D) (E (J 51 (P (P (P (P (P (P (P D D) D) (E (J 337 D) D)) (E (J 413 D) D)) D) D) (E (J 1859 D) D))) D)) (E (J 57 (P (P (P (P (P D (E (J 441 D) D)) D) D) (E (J 1225 D) D)) (E (J 3707 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk599 : (State.search 790993 1002240 29 3).Closed :=
  checkCertificate_sound cert_chunk599 _ (by decide +kernel)

end OddValuation17
