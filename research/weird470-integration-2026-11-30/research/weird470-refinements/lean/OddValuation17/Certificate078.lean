import OddValuation17.Certificate077

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk624 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2093 2688 59 3) chunk616) D) D) (S (State.power 2093 2688 53 1 2) chunk617)) D) D) (S (State.power 2093 2688 47 1 2) chunk618)) D) (S (State.power 2093 2688 43 1 2) chunk619)) (S (State.power 2093 2688 41 1 2) chunk620)) D) (S (State.power 2093 2688 37 1 2) chunk621)) D) D) (E (J 173 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 64883 86016 229 2) chunk622) (E (J 747 D) D)) D) (E (J 793 D) D)) D) D) D) D) D) (E (J 993 D) D)) D) D) D) D) D) (E (J 1385 D) D)) (E (J 1489 D) D)) D) (E (J 1765 D) D)) (E (J 1951 D) D)) D) D) D) D) (E (J 4449 D) D)) (E (J 6121 D) D)) D) D)) (E (J 211 D) (E (J 211 D) D)))) (E (J 277 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 60697 80640 383 2) chunk623) D) (E (J 1057 D) D)) D) D) (E (J 1105 D) D)) D) D) (E (J 1161 D) D)) D) D) D) (E (J 1249 D) D)) D) D) (E (J 1329 D) D)) D) (E (J 1387 D) D)) (E (J 1421 D) D)) D) D) D) D) (E (J 1617 D) D)) D) D) (E (J 1769 D) D)) D) D) D) D) D) D) (E (J 2315 D) D)) D) (E (J 2553 D) D)) (E (J 2693 D) D)) D) (E (J 3035 D) D)) D) D) D) D) D) D) (E (J 5733 D) D)) D) D) D) D) (E (J 18447 D) D)) (E (J 34307 D) D)) D)) (E (J 409 D) (E (J 417 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk624 : (State.search 2093 2688 29 3).Closed :=
  checkCertificate_sound cert_chunk624 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk625 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D D) (E (J 89 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 99 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 95 D) D)) D) D) (E (J 103 D) D)) D) (E (J 109 D) D)) D) D) (E (J 123 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 103 D) D)) D) D) (E (J 113 D) D)) D) (E (J 121 D) D)) D) D) (E (J 137 D) D)) (E (J 145 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk625 : (State.search 48139 61936 61 3).Closed :=
  checkCertificate_sound cert_chunk625 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk626 : Certificate := (P (P (P (P (S (State.search 48139 61936 61 3) chunk625) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 115 D) D)) D) D) D) (E (J 129 D) D)) D) D) (E (J 145 D) D)) D) (E (J 159 D) D)) D) D) (E (J 189 D) D)) (E (J 205 D) D)) D) (E (J 247 D) D)) D) D) (E (J 383 D) D)) D)) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 295 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) (E (J 1387 D) D)) (E (J 5751 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk626 : (State.search 48139 61936 53 3).Closed :=
  checkCertificate_sound cert_chunk626 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk627 : Certificate := (P (P (P (P (P (S (State.search 48139 61936 53 3) chunk626) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 143 D) D)) D) (E (J 147 D) D)) D) D) D) D) D) D) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 187 D) D)) D) (E (J 201 D) D)) (E (J 209 D) D)) D) (E (J 229 D) D)) D) D) D) (E (J 289 D) D)) D) D) (E (J 377 D) D)) D) (E (J 489 D) D)) D) D) (E (J 985 D) D)) (E (J 1579 D) D)) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 257 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 411 D) D)) D) D) D) (E (J 661 D) D)) D) D) (E (J 1413 D) D)) D) (E (J 9537 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk627 : (State.search 48139 61936 43 3).Closed :=
  checkCertificate_sound cert_chunk627 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk628 : Certificate := (P (P (P (S (State.search 48139 61936 43 3) chunk627) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 251 D) D)) D) (E (J 267 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 409 D) D)) (E (J 439 D) D)) D) (E (J 523 D) D)) (E (J 579 D) D)) D) (E (J 757 D) D)) D) D) D) (E (J 2485 D) D)) D)) (E (J 89 D) D))) D) (E (J 109 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 377 D) D)) D) D) (E (J 415 D) D)) (E (J 431 D) D)) D) D) D) D) (E (J 545 D) D)) (E (J 577 D) D)) D) D) (E (J 713 D) D)) D) (E (J 861 D) D)) D) D) D) D) D) D) (E (J 5147 D) D)) D)) (E (J 119 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk628 : (State.search 48139 61936 37 3).Closed :=
  checkCertificate_sound cert_chunk628 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk629 : Certificate := (P (P (P (P (S (State.search 91 112 31 4) chunk607) (E (P (P (P (P (S (State.search 2639 3360 39 3) chunk610) (S (State.power 2639 3360 37 1 2) chunk611)) D) D) (S (State.power 2639 3360 31 1 2) chunk612)) (E (P (P (P (S (State.search 76531 97552 37 3) chunk614) D) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) (E (J 177 D) D)) D) (E (J 185 D) D)) D) D) D) D) D) D) (E (J 225 D) D)) D) (E (J 243 D) D)) (E (J 253 D) D)) D) (E (J 279 D) D)) (E (J 295 D) D)) D) (E (J 335 D) D)) D) D) D) (E (J 483 D) D)) D) D) (E (J 789 D) D)) D) (E (J 1503 D) D)) D)) (E (J 81 D) D))) (E (P (P (P (P (P D D) (E (J 53 D) D)) D) D) (E (J 75 D) D)) D)))) D) D) (E (J 25 (P (S (State.search 2093 2688 29 3) chunk624) D)) (E (J 27 (P (P (P (P (S (State.search 48139 61936 37 3) chunk628) D) D) (E (J 253 D) (E (J 341 D) D))) (E (J 563 D) (E (J 1605 D) D)))) (E (J 27 (P (P (P (P (P (P (P (P (P (P D (E (J 67 D) D)) D) (E (J 77 D) D)) (E (J 85 D) D)) D) (E (J 111 D) D)) D) D) (E (J 259 D) D)) (E (J 589 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk629 : (State.search 91 112 23 4).Closed :=
  checkCertificate_sound cert_chunk629 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk630 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 107 D) D)) D)) D) (E (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 137 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 237 D) (E (J 247 D) D))) D) (E (P (P (P (P D D) D) (E (J 247 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk630 : (State.search 1729 2240 79 3).Closed :=
  checkCertificate_sound cert_chunk630 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk631 : Certificate := (P (P (P (P (S (State.search 1729 2240 79 3) chunk630) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 157 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 181 D) D)) (E (J 189 D) D)) D) (E (J 205 D) D)) D) D) D) (E (J 251 D) D)) D) D) (E (J 315 D) (E (J 331 D) D))) D) (E (J 389 D) (E (J 415 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 263 D) D)) D) D) (E (J 335 D) D)) D) (E (J 419 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 145 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 279 D) D)) D) D) (E (J 359 D) (E (J 377 D) D))) D) (E (J 457 D) (E (J 493 D) D))) D) D) (E (J 863 D) (E (J 1027 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 295 D) D)) D) D) (E (J 385 D) D)) D) (E (J 503 D) D)) D) D) (E (J 1039 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk631 : (State.search 1729 2240 71 3).Closed :=
  checkCertificate_sound cert_chunk631 _ (by decide +kernel)

end OddValuation17
