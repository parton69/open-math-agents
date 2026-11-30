import OddValuation17.Certificate065

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk528 : Certificate := (P (P (P (P (P (P D (E (P D (E (P (P D D) D) (E (P (P D D) D) D))) (E (P (P D D) (E (P (P D D) D) D)) D))) D) D) (S (State.power 1859 2196 23 1 3) chunk525)) D) (E (P (P (P (P (S (State.search 35321 43920 29 3) chunk526) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 81 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) (E (J 117 D) (E (J 121 D) D))) D) D) (E (J 161 D) (E (J 173 D) D))) D) (E (J 235 D) (E (J 269 D) D))) (E (J 319 D) (E (J 391 D) D))) D) (E (J 1779 D) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 149 D) D)) D) D) (E (J 229 D) D)) D) (E (J 411 D) D)) (E (J 755 D) D)) D)) D))) D) (E (P (S (State.search 671099 836676 23 3) chunk527) D) (E (P (P (P D D) (E (J 39 D) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk528 : (State.search 1859 2196 19 4).Closed :=
  checkCertificate_sound cert_chunk528 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk529 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 49 D) (E (J 51 D) D))) D) (E (P (P (P D D) (E (J 51 D) D)) D) D))) (E (P (P (P (P D D) (E (J 53 D) (E (J 55 D) D))) D) (E (J 59 D) (E (J 61 D) D))) (E (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 61 D) (E (J 63 D) D))) D) (E (J 69 D) (E (J 73 D) D))) (E (J 75 D) (E (J 79 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) (E (J 73 D) D)) (E (J 79 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) (E (J 89 D) (E (J 93 D) D))) D) (E (J 109 D) (E (J 115 D) D))) (E (J 123 D) (E (J 133 D) D))) D) (E (J 181 D) (E (J 207 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 79 D) D)) D) D) (E (J 99 D) D)) D) (E (J 121 D) D)) (E (J 141 D) D)) D) (E (J 221 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk529 : (State.search 31603 39528 31 3).Closed :=
  checkCertificate_sound cert_chunk529 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk530 : Certificate := (P (P (P (P (S (State.search 31603 39528 31 3) chunk529) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 111 D) (E (J 117 D) D))) D) (E (J 141 D) (E (J 153 D) D))) (E (J 169 D) (E (J 187 D) D))) D) (E (J 297 D) (E (J 377 D) D))) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 97 D) D)) D) D) (E (J 127 D) D)) D) (E (J 169 D) D)) (E (J 209 D) D)) D) (E (J 453 D) D)) D)) D))) D) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 (P D (E D D))) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) (E (J 153 D) D)) D) D) (E (J 195 D) D)) (E (J 219 D) D)) D) D) (E (J 373 D) (E (J 429 D) D))) D) D) (E (J 3207 D) D))) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) (E (J 179 D) D)) D) (E (J 211 D) D)) D) D) (E (J 303 D) D)) (E (J 363 D) D)) D) D) (E (J 1159 D) D)) D)) (E (J 49 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk530 : (State.search 31603 39528 23 3).Closed :=
  checkCertificate_sound cert_chunk530 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk531 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) (E (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 73 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) (E (J 83 D) D)) D) D) (E (J 97 D) D)) D) D) (E (J 127 D) D)) D) (E (J 169 D) D)) (E (J 207 D) D)) D) (E (J 445 D) D)) D)) D)) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 175 D) D)) D) (E (J 265 D) D)) (E (J 375 D) D)) D) (E (J 10821 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk531 : (State.search 537251 674172 29 3).Closed :=
  checkCertificate_sound cert_chunk531 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk532 : Certificate := (E (P (P (S (State.search 31603 39528 23 3) chunk530) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 159 D) D)) D) D) (E (J 165 D) D)) (E (J 167 D) D)) D) D) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) (E (J 199 D) D)) D) (E (J 209 D) D)) D) D) D) D) D) D) (E (J 261 D) D)) D) (E (J 285 D) D)) (E (J 299 D) D)) D) (E (J 337 D) D)) (E (J 359 D) D)) D) (E (J 421 D) D)) D) D) D) (E (J 685 D) D)) D) D) (E (J 1525 D) D)) D) (E (J 18947 D) D))) (E (J 99 D) (E (J 99 D) D)))) (E (P (P (P (P (P (S (State.search 537251 674172 29 3) chunk531) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 163 D) D)) D) (E (J 181 D) D)) D) D) (E (J 221 D) D)) (E (J 243 D) D)) D) (E (J 303 D) D)) D) D) (E (J 543 D) D)) (E (J 771 D) D)) D) D)) (E (J 59 D) D))) D) (E (J 105 D) (E (J 147 D) D))) (E (P (P (P (P (P D D) D) (E (J 55 D) D)) D) (E (J 107 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk532 : (State.power 1859 2196 17 1 3).Closed :=
  checkCertificate_sound cert_chunk532 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk533 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 45 D) D)) D)) D) (E (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 59 D) D)) D) (E (J 67 D) D)) (E (J 73 D) D)) D) (E (J 91 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 79 D) D)) (E (J 87 D) D)) D) (E (J 113 D) D)) D) D) (E (J 269 D) D)) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) (E (J 173 D) D)) D) (E (J 261 D) D)) (E (J 369 D) D)) D) (E (J 7049 D) D))) (E (J 39 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk533 : (State.search 459173 571200 23 3).Closed :=
  checkCertificate_sound cert_chunk533 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk534 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 51 D) D)) D) D)) (E (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 61 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 63 D) D)) D) (E (J 71 D) D)) (E (J 77 (P D (E D D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 93 D) D)) D) (E (J 113 D) D)) (E (J 131 D) D)) D) (E (J 197 D) D)) D) D) D)) (E (J 33 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (J 117 D) D)) D) (E (J 151 D) D)) (E (J 181 D) D)) D) (E (J 341 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk534 : (State.search 410839 514080 29 3).Closed :=
  checkCertificate_sound cert_chunk534 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk535 : Certificate := (P (P (P (P (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E (J 47 D) D)) (E (J 49 D) D)) D) (E (J 57 D) D)) D) D) (E (J 79 D) D)) D)) D) D) (E (P D D) D))) D) (E (P (S (State.search 459173 571200 23 3) chunk533) D) (E (P (P (P (P D D) D) (E (J 39 D) D)) D) D))) (E (P (P (P (P (P (S (State.search 410839 514080 29 3) chunk534) D) D) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 163 D) D)) D) D) (E (J 213 D) D)) (E (J 241 D) D)) D) D) (E (J 443 D) D)) D) D)) (E (J 51 D) D))) D) (E (J 81 (P (P (P (P (P (P (P (P D (E (J 511 D) D)) D) D) D) (E (J 963 D) D)) D) D) (E (J 4253 D) D))) (E (J 103 D) D))) (E (P (P (P (P (P (P D (E (J 37 D) D)) D) D) (E (J 55 D) D)) D) (E (J 111 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk535 : (State.search 24167 28560 17 4).Closed :=
  checkCertificate_sound cert_chunk535 _ (by decide +kernel)

end OddValuation17
