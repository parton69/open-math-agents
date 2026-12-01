import OddHighExponent.Certificate060

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk488 : Certificate := (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P D D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 55 D) D)) (E (J 59 D) D)) D) (E (J 69 D) D)) D) D) D)) D)) D) D) (E (P D D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D))) (E (S (State.search 187 216 19 5) chunk476) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D (E (J 41 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 79 D) D)) D) D) D)) D) D)) D))) D) (E (P (S (State.search 143 168 17 5) chunk487) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 77 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 107 D) D)) D) D) (E (J 241 D) D)) D)) D) D) (E (J 35 (P (P D D) (E (J 1777 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 181 D) D)) D) D) D)) (E (J 31 (P (P (P D (E (J 297 D) D)) D) D)) D)) D) D) (E (J 45 D) D)) D) (E (J 77 D) D)) D)) D) (E (P (P D (E (P D (E (J 81 D) D)) D)) D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk488 : (State.search 11 12 13 6).Closed :=
  checkCertificate_sound cert_chunk488 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk489 : Certificate := (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (P (P D D) D) D)) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 35 (P D (E (J 919 D) D))) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 51 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 95 D) D)) (E (J 121 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 91 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 139 D) D)) D) D) (E (J 481 D) D)) D)) D) D) (E (J 39 (P D (E (J 937 D) D))) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 289 D) D)) D) D) D)) (E (J 35 (P (P D D) (E (J 775 D) D))) D)) D) D) (E (J 51 D) D)) D) (E (J 93 D) D)) D)) D) (E (P (P D (E (P D (E (J 195 D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk489 : (State.search 121 133 13 6).Closed :=
  checkCertificate_sound cert_chunk489 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk490 : Certificate := (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 67 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 75 D) D)) D) D) (E (J 89 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) (E (J 143 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) (E (J 121 D) D)) D) D) (E (J 169 D) D)) D) (E (J 253 D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 527 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 1265 D) D))) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) (E (J 189 D) D)) D) (E (J 223 D) D)) D) D) (E (J 331 D) D)) (E (J 405 D) D)) D) D) (E (J 1723 D) D))) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk490 : (State.search 4669 5760 31 4).Closed :=
  checkCertificate_sound cert_chunk490 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk491 : Certificate := (E (P (P (P (P (P (P (P (P (P D (E (P D (E (P D D) D)) D)) D) (E (P (P (P D (E (P D D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 59 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 57 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 61 (P D D)) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 63 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 75 D) D)) D) D) (E (J 87 D) D)) D) D) (E (J 109 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 125 D) D)) D) (E (J 163 D) D)) D)) D) D)) D) D) D)) (E (S (State.search 4669 5760 31 4) chunk490) D)) D) D) (E (P D D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk491 : (State.power 7 8 23 1 5).Closed :=
  checkCertificate_sound cert_chunk491 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk492 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 65 D) D)) (E (J 69 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 119 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 187 D) D)) D) D) (E (J 337 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 87 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 213 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 151 D) D)) D) D) (E (J 193 D) D)) (E (J 215 D) D)) D) D) (E (J 361 D) D)) D) D) (E (J 2515 D) D))) D)) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 147 D) D)) (E (J 157 D) D)) D) (E (J 181 D) D)) D) D) (E (J 245 D) D)) (E (J 283 D) D)) D) D) (E (J 605 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk492 : (State.search 4123 5120 37 4).Closed :=
  checkCertificate_sound cert_chunk492 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk493 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 195 D) D)) D) D) D)) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) (E (J 197 D) D)) D) D) (E (J 315 D) D)) D) D) (E (J 1225 D) D))) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 107 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 201 D) D)) (E (J 225 D) D)) D) D) (E (J 393 D) D)) D) D) D)) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P D (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 223 D) D)) D) D) (E (J 329 D) D)) (E (J 401 D) D)) D) D) (E (J 1649 D) D))) D)) (E (J 53 (P (P (P (P (P (P (P (P (P (P D (E (J 217 D) D)) (E (J 237 D) D)) D) (E (J 295 D) D)) D) D) (E (J 517 D) D)) (E (J 723 D) D)) D) D)) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk493 : (State.search 3857 4800 37 4).Closed :=
  checkCertificate_sound cert_chunk493 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk494 : Certificate := (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (P D D) D)) D) D)) (E (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 61 D) D)) D) D) D)) D) D)) D)) D) (E (P (P (P (P (P (P D D) (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) (E (J 73 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 69 D) D)) D) D) (E (J 81 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) (E (J 123 D) D)) D) D)) D)) D) D)) D) D) (E (P (P (S (State.search 4123 5120 37 4) chunk492) D) D) D)) (E (P (P (P (S (State.search 3857 4800 37 4) chunk493) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 163 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 179 D) D)) D) D) (E (J 241 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 221 D) D)) D) (E (J 269 D) D)) D) D) (E (J 443 D) D)) (E (J 585 D) D)) D) D) D)) D) D) (E (J 61 (P (P (P (P (P (P (P D D) (E (J 391 D) D)) (E (J 461 D) D)) D) (E (J 747 D) D)) D) D)) D)) D) (E (J 69 (P (P (P (P D D) D) (E (J 1633 D) D)) (E (J 4321 D) D))) D)) (E (J 75 (P (P D (E (J 1883 D) D)) D)) D)) D) (E (J 93 D) D)) D) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk494 : (State.search 133 160 29 5).Closed :=
  checkCertificate_sound cert_chunk494 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk495 : Certificate := (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 117 D) D)) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 161 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 173 D) D)) D) D) (E (J 233 D) D)) (E (J 267 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 159 D) D)) D) D) D)) (E (P (P (P (P D (E (J 175 D) D)) D) D) (E (J 235 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 263 D) D)) D) D) (E (J 425 D) D)) (E (J 553 D) D)) D) D) D)) D) D) (E (J 61 (P (P (P (P (P (P D (E (J 377 D) D)) (E (J 441 D) D)) D) (E (J 695 D) D)) D) D)) D)) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 195 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 217 D) D)) D) D) (E (J 319 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P D (E (J 283 D) D)) D) (E (J 371 D) D)) D) D) (E (J 801 D) D)) (E (J 1427 D) D)) D)) D)) D) D) (E (J 65 (P (P (P (P D (E (J 649 D) D)) (E (J 861 D) D)) D) (E (J 3015 D) D))) D)) D) (E (J 75 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk495 : (State.search 3059 3840 41 4).Closed :=
  checkCertificate_sound cert_chunk495 _ (by decide +kernel)

end OddHighExponent
