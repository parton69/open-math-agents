import OddValuation17.Certificate125

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1008 : Certificate := (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 119 D) D)) D) D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) (E (J 167 D) D))) D) D) (E (P (P (P (P D D) (E (J 169 D) D)) D) D) D))) (E (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1008 : (State.power 95 120 59 1 3).Closed :=
  checkCertificate_sound cert_chunk1008 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1009 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 107 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) (E (J 181 D) D)) (E (J 195 D) D)) D) (E (J 233 D) (E (J 245 D) D))) D) D) (E (P (P (P (P (P (P D (E (J 191 D) D)) (E (J 205 D) D)) D) (E (J 247 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1009 : (State.search 5035 6480 61 3).Closed :=
  checkCertificate_sound cert_chunk1009 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1010 : Certificate := (E (P (P (P (S (State.search 5035 6480 61 3) chunk1009) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) (E (J 265 D) (E (J 283 D) D))) D) D) (E (J 433 D) (E (J 489 D) D))) (E (P (P (P (P (P (P (P D (E (J 213 D) D)) (E (J 233 D) D)) D) (E (J 287 D) D)) D) D) (E (J 493 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 151 D) D)) (E (J 161 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 217 D) D)) (E (J 235 D) D)) D) (E (J 293 D) D)) D) D) (E (J 511 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1010 : (State.power 95 120 53 1 3).Closed :=
  checkCertificate_sound cert_chunk1010 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1011 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) D) (E (J 107 D) D)) D) D) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 135 D) D)) D) (E (J 145 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 109 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) (E (J 141 D) D)) D) (E (J 155 D) D)) D) D) (E (J 183 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 111 D) D)) D) (E (J 117 D) D)) (E (J 119 D) D)) D) (E (J 125 D) D)) D) D) D) (E (J 141 D) D)) D) D) (E (J 161 D) D)) D) (E (J 177 D) D)) D) D) (E (J 217 D) D)) (E (J 237 D) D)) D) (E (P (P D (E (J 249 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1011 : (State.search 4465 5760 67 3).Closed :=
  checkCertificate_sound cert_chunk1011 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1012 : Certificate := (P (P (P (P (S (State.search 4465 5760 67 3) chunk1011) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 239 D) D)) D) D) (E (J 317 D) D)) (E (J 361 D) (E (J 389 D) D))) D) (E (J 515 D) (E (J 581 D) D))) D) D) (E (P (P (P (P (P (P (P D D) (E (J 347 D) D)) (E (J 399 D) D)) D) (E (J 597 D) D)) D) D) D))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 199 D) D)) D) D) (E (J 235 D) D)) D) (E (J 275 D) D)) D) D) (E (J 383 D) D)) (E (J 449 D) (E (J 493 D) D))) D) (E (J 719 D) (E (J 853 D) D))) D) D)) (E (J 61 (P (P (P (P (P (P (P (P D D) D) (E (J 431 D) D)) (E (J 515 D) D)) D) (E (J 901 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1012 : (State.search 4465 5760 59 3).Closed :=
  checkCertificate_sound cert_chunk1012 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1013 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 201 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 193 D) D)) D) D) (E (J 241 D) D)) (E (J 265 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 231 D) D)) D) (E (J 267 D) D)) D) D) (E (J 369 D) D)) (E (J 429 D) D)) D) (E (J 669 D) D)) D) D) D)) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P D (E (J 263 D) D)) D) (E (J 313 D) D)) D) D) (E (J 463 D) D)) (E (J 563 D) D)) D) (E (J 1053 D) D)) D) D)) D)) D) D) (E (J 71 (P (P (P (P (P (P (P (P D D) D) (E (J 525 D) D)) D) (E (J 769 D) D)) D) D) (E (J 3665 D) D))) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1013 : (State.search 209855 270840 49 3).Closed :=
  checkCertificate_sound cert_chunk1013 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1014 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 85 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E D D)) D) (E (J 89 D) D)) D) D) (E (J 97 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) D)) D) D) (E (P (P D D) D) D))) (S (State.power 95 120 59 1 3) chunk1008)) D) D) (S (State.power 95 120 53 1 3) chunk1010)) D) D) (E (P (P (P (P (P (S (State.search 4465 5760 59 3) chunk1012) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 141 D) D)) D) D) (E (J 149 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 199 D) D)) D) (E (J 215 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 317 D) D)) D) D) (E (J 425 D) D)) D) (E (J 573 D) D)) D) D) (E (J 1397 D) (E (J 1883 D) D))) (E (J 2981 D) (E (J 7151 D) D)))) (E (J 71 (P (P (P (P (P (P D (E (J 501 D) D)) D) (E (J 717 D) D)) D) D) (E (J 2727 D) D))) D))) D) D) (E (S (State.search 209855 270840 49 3) chunk1013) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1014 : (State.search 95 120 47 4).Closed :=
  checkCertificate_sound cert_chunk1014 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk1015 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk1015 : (State.search 4085 5280 73 3).Closed :=
  checkCertificate_sound cert_chunk1015 _ (by decide +kernel)

end OddValuation17
