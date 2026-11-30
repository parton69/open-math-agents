import OddValuation17.Certificate107

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk864 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D (E D D)) D) (E (J 113 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 117 D) D)) (E (J 121 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 123 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 135 D) D)) D) (E (J 143 D) D)) D) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 143 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 179 D) D)) D) D) D) (E (J 215 D) D)) D) D) (E (J 261 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk864 : (State.search 25333 32832 79 3).Closed :=
  checkCertificate_sound cert_chunk864 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk865 : Certificate := (P (P (P (P (S (State.search 25333 32832 79 3) chunk864) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 139 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 195 D) D)) (E (J 203 D) D)) D) (E (J 221 D) D)) D) D) D) (E (J 277 D) D)) D) D) (E (J 357 D) D)) D) (E (J 453 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 147 D) D)) D) (E (J 153 D) D)) D) D) D) D) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) (E (J 195 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 241 D) D)) D) D) D) (E (J 309 D) D)) D) D) (E (J 413 D) D)) D) (E (J 549 D) D)) D) D) (E (J 1259 D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk865 : (State.search 25333 32832 71 3).Closed :=
  checkCertificate_sound cert_chunk865 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk866 : Certificate := (P (P (P (P (P (S (State.search 25333 32832 71 3) chunk865) D) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 155 D) D)) (E (J 159 D) D)) D) D) (E (J 167 D) D)) D) (E (J 175 D) D)) D) D) D) D) D) D) (E (J 209 D) D)) D) (E (J 225 D) D)) (E (J 233 D) D)) D) (E (J 255 D) D)) (E (J 269 D) D)) D) (E (J 301 D) D)) D) D) D) (E (J 417 D) D)) D) D) (E (J 627 D) D)) D) (E (J 1007 D) D)) D) D)) D)) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 165 D) D)) D) D) (E (J 173 D) D)) D) D) (E (J 181 D) D)) (E (J 183 D) D)) D) D) D) D) (E (J 201 D) D)) (E (J 205 D) D)) D) D) (E (J 221 D) D)) D) (E (J 233 D) D)) D) D) D) D) D) D) (E (J 301 D) D)) D) (E (J 333 D) D)) (E (J 353 D) D)) D) (E (J 405 D) D)) (E (J 439 D) D)) D) (E (J 535 D) D)) D) D) D) (E (J 1049 D) D)) D) D) (E (J 6683 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk866 : (State.search 25333 32832 61 3).Closed :=
  checkCertificate_sound cert_chunk866 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk867 : Certificate := (P (P (P (P (S (State.search 25333 32832 61 3) chunk866) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 177 D) D)) D) (E (J 183 D) D)) D) D) (E (J 191 D) D)) D) D) (E (J 201 D) D)) (E (J 203 D) D)) D) D) D) D) (E (J 227 D) D)) (E (J 231 D) D)) D) D) (E (J 251 D) D)) D) (E (J 267 D) D)) D) D) D) D) D) D) (E (J 361 D) D)) D) (E (J 409 D) D)) (E (J 439 D) D)) D) (E (J 521 D) D)) (E (J 579 D) D)) D) (E (J 755 D) D)) D) D) D) (E (J 2463 D) D)) D)) D)) D) D) (E (J 101 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 253 D) D)) D) D) (E (J 269 D) D)) D) (E (J 279 D) D)) D) D) (E (J 299 D) D)) D) D) (E (J 323 D) D)) (E (J 333 D) D)) D) D) D) D) (E (J 395 D) D)) (E (J 413 D) D)) D) D) (E (J 479 D) D)) D) (E (J 539 D) D)) D) D) D) D) D) D) (E (J 1131 D) D)) D) (E (J 1779 D) D)) (E (J 2551 D) D)) D) (E (J 30979 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk867 : (State.search 25333 32832 53 3).Closed :=
  checkCertificate_sound cert_chunk867 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk868 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 117 D) D)) D) D)) (E (P (P (P (P D D) (E (J 119 D) D)) D) (E (J 125 D) D)) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 127 D) D)) D) (E (J 133 D) D)) (E (J 137 D) D)) D) (E (J 143 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 157 D) D)) D) D)) D) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 135 D) D)) D) D) D) D) D) D) (E (J 155 D) D)) D) (E (J 163 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk868 : (State.search 23177 30096 89 3).Closed :=
  checkCertificate_sound cert_chunk868 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk869 : Certificate := (P (P (P (P (P (S (State.search 23177 30096 89 3) chunk868) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) D) D) D) D) D) D) (E (J 177 D) D)) D) (E (J 187 D) D)) (E (J 193 D) D)) D) (E (J 207 D) D)) (E (J 215 D) D)) D) (E (J 237 D) D)) D) D) D) (E (J 303 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 149 D) D)) (E (J 151 D) D)) D) D) (E (J 159 D) D)) D) (E (J 165 D) D)) D) D) D) D) D) D) (E (J 197 D) D)) D) (E (J 211 D) D)) (E (J 219 D) D)) D) (E (J 237 D) D)) (E (J 249 D) D)) D) (E (J 277 D) D)) D) D) D) (E (J 371 D) D)) D) D) (E (J 527 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk869 : (State.search 23177 30096 79 3).Closed :=
  checkCertificate_sound cert_chunk869 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk870 : Certificate := (P (P (P (P (S (State.search 23177 30096 79 3) chunk869) D) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) D) D) (E (J 175 D) D)) (E (J 179 D) D)) D) D) (E (J 191 D) D)) D) (E (J 199 D) D)) D) D) D) D) D) D) (E (J 247 D) D)) D) (E (J 269 D) D)) (E (J 281 D) D)) D) (E (J 313 D) D)) (E (J 333 D) D)) D) (E (J 385 D) D)) D) D) D) (E (J 597 D) D)) D) D) (E (J 1151 D) D)) D) (E (J 3761 D) D))) D)) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 163 D) D)) D) D) (E (J 171 D) D)) (E (J 173 D) D)) D) D) D) D) (E (J 189 D) D)) (E (J 193 D) D)) D) D) (E (J 205 D) D)) D) (E (J 215 D) D)) D) D) D) D) D) D) (E (J 273 D) D)) D) (E (J 299 D) D)) (E (J 315 D) D)) D) (E (J 357 D) D)) (E (J 383 D) D)) D) (E (J 453 D) D)) D) D) D) (E (J 775 D) D)) D) D) (E (J 2049 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk870 : (State.search 23177 30096 71 3).Closed :=
  checkCertificate_sound cert_chunk870 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk871 : Certificate := (P (P (P (P (P (S (State.search 23177 30096 71 3) chunk870) D) (E (J 85 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 177 D) D)) D) (E (J 181 D) D)) D) D) (E (J 189 D) D)) D) D) (E (J 199 D) D)) (E (J 201 D) D)) D) D) D) D) (E (J 223 D) D)) (E (J 229 D) D)) D) D) (E (J 247 D) D)) D) (E (J 263 D) D)) D) D) D) D) D) D) (E (J 353 D) D)) D) (E (J 399 D) D)) (E (J 429 D) D)) D) (E (J 507 D) D)) (E (J 561 D) D)) D) (E (J 725 D) D)) D) D) D) (E (J 2165 D) D)) D)) D)) D) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 225 D) D)) D) D) (E (J 237 D) D)) D) (E (J 245 D) D)) D) D) (E (J 259 D) D)) D) D) (E (J 279 D) D)) (E (J 285 D) D)) D) D) D) D) (E (J 331 D) D)) (E (J 343 D) D)) D) D) (E (J 387 D) D)) D) (E (J 425 D) D)) D) D) D) D) D) D) (E (J 725 D) D)) D) (E (J 945 D) D)) (E (J 1127 D) D)) D) (E (J 1895 D) D)) (E (J 2963 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk871 : (State.search 23177 30096 61 3).Closed :=
  checkCertificate_sound cert_chunk871 _ (by decide +kernel)

end OddValuation17
