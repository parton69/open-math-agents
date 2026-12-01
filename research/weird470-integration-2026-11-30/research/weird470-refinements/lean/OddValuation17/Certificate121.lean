import OddValuation17.Certificate120

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk968 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) (E (J 129 D) D)) (E (J 135 D) (E (J 139 D) D))) D) (E (P (P D (E (J 141 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 115 D) D)) D) D) (E (J 127 D) D)) D) (E (J 137 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) (E (J 175 D) D))) D) (E (J 197 D) (E (J 207 D) D))) D) D) (E (P (P (P (P (P (P (P (P D D) D) (E (J 167 D) D)) (E (J 177 D) D)) D) (E (J 209 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk968 : (State.search 4255 5472 61 3).Closed :=
  checkCertificate_sound cert_chunk968 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk969 : Certificate := (P (P (P (P (S (State.search 4255 5472 61 3) chunk968) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) (E (J 181 D) D))) (E (J 187 D) (E (J 193 D) D))) D) (E (J 221 D) (E (J 233 D) D))) D) D) (E (J 325 D) (E (J 357 D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (J 155 D) D)) D) D) (E (J 183 D) D)) (E (J 197 D) D)) D) (E (J 237 D) D)) D) D) (E (J 359 D) D)) D))) D) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 129 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) (E (J 261 D) (E (J 273 D) D))) (E (J 289 D) (E (J 307 D) D))) D) (E (J 381 D) (E (J 415 D) D))) D) D) (E (J 847 D) (E (J 1091 D) D))) (E (J 1579 D) (E (J 2849 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 195 D) D)) D) (E (J 221 D) D)) D) D) (E (J 287 D) D)) (E (J 321 D) D)) D) (E (J 439 D) D)) D) D) (E (J 1203 D) D)) (E (J 3519 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk969 : (State.search 4255 5472 53 3).Closed :=
  checkCertificate_sound cert_chunk969 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk970 : Certificate := (P (P (P (P (P (S (State.search 4255 5472 53 3) chunk969) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) D) (E (J 137 D) D)) D) D) D) D) D) D) (E (J 159 D) D)) D) (E (J 167 D) D)) (E (J 173 D) D)) D) (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 207 D) D)) D) D) D) (E (J 255 D) D)) D) D) (E (J 321 D) D)) D) (E (J 399 D) D)) D) D) (E (J 679 D) (E (J 775 D) D))) (E (J 915 D) (E (J 1113 D) D))) D) (E (J 3785 D) (E (J 22371 D) D)))) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 289 D) D)) D) D) (E (J 375 D) D)) D) (E (J 485 D) D)) D) D) (E (J 969 D) D)) (E (J 1539 D) D)) D)) D))) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 181 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 507 D) D)) D) D) (E (J 857 D) D)) D) (E (J 1771 D) (E (J 2461 D) D))) D)) (E (J 77 (P (P (P (P (P (P (P (P (P (P D (E (J 423 D) D)) D) D) D) (E (J 693 D) D)) D) D) (E (J 1565 D) D)) D) (E (J 27809 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk970 : (State.search 4255 5472 43 3).Closed :=
  checkCertificate_sound cert_chunk970 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk971 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P D D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 151 D) D)) D) D) (E (J 179 D) D)) (E (J 193 D) D)) D) (E (J 229 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 133 D) D)) D) D) (E (J 151 D) D)) D) (E (J 165 D) D)) D) D) (E (J 199 D) D)) (E (J 215 D) D)) D) (E (J 263 D) D)) D) D) (E (J 425 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk971 : (State.search 157435 202608 59 3).Closed :=
  checkCertificate_sound cert_chunk971 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk972 : Certificate := (P (P (P (P (P (P (P (P (P (S (State.search 157435 202608 59 3) chunk971) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 179 D) D)) D) D) (E (J 209 D) D)) D) (E (J 241 D) D)) D) D) (E (J 319 D) D)) (E (J 365 D) D)) D) (E (J 521 D) D)) D) D) (E (J 2131 D) D))) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 243 D) D)) D) D) D) (E (J 313 D) D)) D) D) (E (J 417 D) D)) D) (E (J 559 D) D)) D) D) (E (J 1311 D) D)) (E (J 2617 D) D))) D)) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 361 D) D)) (E (J 387 D) D)) D) (E (J 459 D) D)) D) D) D) (E (J 793 D) D)) D) D) (E (J 2193 D) D)) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P D (E (J 601 D) D)) (E (J 679 D) D)) D) (E (J 937 D) D)) D) D) D) (E (J 6629 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk972 : (State.search 157435 202608 41 3).Closed :=
  checkCertificate_sound cert_chunk972 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk973 : Certificate := (P (P (P (S (State.search 115 144 43 4) chunk963) (S (State.power 115 144 41 1 3) chunk967)) D) (E (P (P (S (State.search 4255 5472 43 3) chunk970) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 169 D) D)) D) D) (E (J 175 D) D)) D) D) (E (J 183 D) D)) (E (J 187 D) D)) D) D) D) D) (E (J 205 D) D)) (E (J 209 D) D)) D) D) (E (J 225 D) D)) D) (E (J 239 D) D)) D) D) D) D) D) D) (E (J 309 D) D)) D) (E (J 345 D) D)) (E (J 365 D) D)) D) (E (J 421 D) D)) (E (J 457 D) D)) D) (E (J 561 D) D)) D) D) D) (E (J 1159 D) D)) D) D) (E (J 16971 D) D))) (E (J 85 (P (P (P (P (P (P (P (P D (E (J 623 D) D)) D) (E (J 835 D) D)) D) D) D) (E (J 3555 D) D)) D)) D))) D) (E (P (S (State.search 157435 202608 41 3) chunk972) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk973 : (State.search 115 144 37 4).Closed :=
  checkCertificate_sound cert_chunk973 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk974 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 127 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) (E (J 113 D) D)) (E (J 115 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 153 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) (E (J 119 D) D)) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 139 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 183 D) D)) D) (E (J 205 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk974 : (State.search 3565 4608 73 3).Closed :=
  checkCertificate_sound cert_chunk974 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk975 : Certificate := (P (P (P (S (State.search 3565 4608 73 3) chunk974) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 121 D) D)) D) (E (J 125 D) D)) (E (J 129 D) D)) D) (E (J 135 D) D)) (E (J 139 D) D)) D) (E (J 147 D) D)) D) D) D) (E (J 169 D) D)) D) D) (E (J 195 D) D)) D) (E (J 223 D) D)) D) D) (E (J 289 D) (E (J 305 D) D))) (E (P D (E (J 305 D) D)) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) (E (J 157 D) D)) D) (E (J 167 D) D)) D) D) D) (E (J 197 D) D)) D) D) (E (J 235 D) D)) D) (E (J 273 D) D)) D) D) (E (J 379 D) (E (J 409 D) D))) (E (J 443 D) (E (J 487 D) D))) D) (E (P (P (P (P (P D D) D) (E (J 415 D) D)) (E (J 491 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk975 : (State.search 3565 4608 67 3).Closed :=
  checkCertificate_sound cert_chunk975 _ (by decide +kernel)

end OddValuation17
