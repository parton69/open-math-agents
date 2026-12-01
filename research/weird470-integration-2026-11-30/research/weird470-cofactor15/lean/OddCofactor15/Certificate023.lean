import OddCofactor15.Certificate022
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk184 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) D)) D) (E (J 159 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) D)) D) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk184 : (State.search 4945 6336 49 3).Closed :=
  checkCertificate_sound cert_chunk184 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk185 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 89 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 97 D) D)) (E (J 101 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 131 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 141 D) D)) D) D) (E (J 177 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 267 D) D)) (E (J 311 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk185 : (State.search 4715 6048 53 3).Closed :=
  checkCertificate_sound cert_chunk185 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk186 : Certificate := (P (P (P (S (State.search 115 144 47 4) chunk183) D) (E (P (P (S (State.search 4945 6336 49 3) chunk184) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 513 D) D)) D) D) (E (J 15171 D) D))) D)) D) D)) (E (P (P (P (P (P (S (State.search 4715 6048 53 3) chunk185) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 175 D) D)) D) (E (J 197 D) D)) D) D) (E (J 247 D) D)) (E (J 273 D) D)) D) (E (J 353 D) D)) D) D) (E (J 719 D) D)) (E (J 1185 D) D)) D)) D)) D) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 579 D) D)) D) (E (J 1113 D) D)) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk186 : (State.search 115 144 41 4).Closed :=
  checkCertificate_sound cert_chunk186 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk187 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 101 D) D)) D) D) D)) (E (P (P (P (P D (E (J 105 D) D)) D) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 197 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) D)) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) D)) (E (J 289 D) D)) D) (E (J 381 D) D)) D) D) (E (J 847 D) D)) (E (J 1579 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk187 : (State.search 4255 5472 53 3).Closed :=
  checkCertificate_sound cert_chunk187 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk188 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) D)) (E (P (P (P (P (P (P D (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 235 D) D)) D) (E (J 273 D) D)) D) D) (E (J 379 D) D)) (E (J 443 D) D)) D) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P D (E (J 275 D) D)) D) D) (E (J 355 D) D)) D) (E (J 451 D) D)) D) D) (E (J 843 D) D)) (E (J 1241 D) D)) D)) D)) (E (J 69 (P (P (P (P (P (P (P (P (P (P D (E (J 325 D) D)) D) D) (E (J 441 D) D)) D) (E (J 599 D) D)) D) D) (E (J 1563 D) D)) (E (J 3861 D) D))) D)) D)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk188 : (State.search 3565 4608 57 3).Closed :=
  checkCertificate_sound cert_chunk188 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk189 : Certificate := (P (P (P (P (P (S (State.search 115 144 41 4) chunk186) D) (E (P (P (P (P (P (P (P (S (State.search 4255 5472 53 3) chunk187) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 255 D) D)) D) D) (E (J 321 D) D)) D) (E (J 399 D) D)) D) D) (E (J 679 D) D)) (E (J 915 D) D)) D) (E (J 3785 D) D))) D)) D) (E (J 75 (P (P (P (P (P (P (P (P (P D D) D) (E (J 507 D) D)) D) D) (E (J 857 D) D)) D) (E (J 1771 D) D)) D)) D)) (E (J 81 (P (P (P (P (P (P (P D D) D) D) (E (J 1159 D) D)) D) D) (E (J 16955 D) D))) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 3565 4608 57 3) chunk188) D) (E (J 79 (P (P (P (P (P (P (P D D) D) (E (J 843 D) D)) D) D) (E (J 2605 D) D)) D)) D)) D) D) (E (J 99 D) D)) D) (E (J 123 D) D)) (E (J 143 D) D)) D) (E (J 227 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk189 : (State.search 115 144 31 4).Closed :=
  checkCertificate_sound cert_chunk189 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk190 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 229 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 301 D) D)) D) (E (J 367 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 339 D) D)) D) (E (J 427 D) D)) D) D) (E (J 765 D) D)) D)) D) (E (J 69 (P (P (P (P (P (P (P (P (P D D) D) (E (J 473 D) D)) D) (E (J 663 D) D)) D) D) (E (J 2089 D) D)) (E (J 10195 D) D))) D)) D) D) (E (J 77 (P (P (P (P (P (P (P D D) (E (J 681 D) D)) D) D) (E (J 1509 D) D)) D) (E (J 16633 D) D))) D)) (E (J 81 (P (P (P (P (P D D) (E (J 1087 D) D)) D) D) (E (J 8613 D) D))) D)) D) D) (E (J 97 D) D)) D) D) (E (J 125 D) D)) D) (E (J 167 D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk190 : (State.search 3335 4320 43 3).Closed :=
  checkCertificate_sound cert_chunk190 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk191 : Certificate := (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 107 D) D)) (E (J 111 D) D)) D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (P (P (P D (E (J 113 D) D)) (E (J 117 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) (E (J 135 D) D)) (E (J 143 D) D)) D) (E (J 161 D) D)) D) D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) D) (E (J 181 D) D)) (E (J 195 D) D)) D) (E (J 233 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) (E (J 265 D) D)) D) D) (E (J 433 D) D)) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk191 : (State.search 95 120 53 4).Closed :=
  checkCertificate_sound cert_chunk191 _ (by decide +kernel)

end OddCofactor15
